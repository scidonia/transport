import Transport.Mltt.BranchPiSubst
import Transport.Mltt.HasTypeDepRename
import Transport.Mltt.HasTypeSubstGeneral

set_option linter.deprecated false

/-!
# Substitution for dependent elimination

`HasTypeDep` carries its own core term formers, its own `rollDep`, and
`caseDep`.  This file shows that a typed context morphism
`CtxMapDep env σ Γ Δ` transports a derivation across substitution:
substituting every term by `σ` gives a derivation in `Δ` at the substituted
term and type.

The morphism names a `HasTypeDep` derivation for each variable's image, which
is why it is not the old `CtxMap`: the old judgment's typing of an arbitrary
substituted term is not a `HasTypeDep` derivation, and the variable rule is
where the two relations would otherwise have to meet.

The `rollDep` rule substitutes the whole argument list into the constructor
result indices, so `WellFormedEnvFull` scopes those indices and lets the
argument-list equality go through.  The `caseDep` rule lifts the morphism
through the case-motive context with `caseMotiveCtx_CtxMapDep`, and rewrites
each branch's `branchPi` telescope with `branchPi_subst`, which is where the
branch-ordering invariant `EnvBranchOrdered` and the result-index arity
`EnvIndexArity` enter.  Extending the morphism under a binder weakens the
tail's derivation with `hasTypeDep_rename_general`.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Subst
open Transport.Mltt.Conventions

/-! ## A dependent context morphism -/

/-- A typed context morphism for `HasTypeDep`: every variable of `Γ` has an
image in `Δ` at the substituted type, typed by the dependent judgment. -/
def CtxMapDep (env : Env) (σ : Nat → Tm) (Γ Δ : Ctx) : Prop :=
  ∀ x A, ctxLookup Γ x = some A → HasTypeDep env Δ (σ x) (Tm.subst σ A)

/-- The identity dependent context morphism: the variable rule plus
`subst_var`. -/
theorem CtxMapDep.id (env : Env) (Γ : Ctx) : CtxMapDep env Tm.var Γ Γ := by
  intro x A hx
  simpa [subst_var] using HasTypeDep.var (env := env) Γ x A hx

/-- The morphism extends under a binder: the fresh variable is mapped to
itself at the substituted binder type, and the previous variables are shifted
past the new binder at the weakening `Tm.shift 1 0`. -/
theorem CtxMapDep.extend {env : Env} {σ : Nat → Tm} {Γ Δ : Ctx} {A : Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (h : CtxMapDep env σ Γ Δ) :
    CtxMapDep env (Tm.upSub σ) (A :: Γ) (Tm.subst σ A :: Δ) := by
  intro x A' hx
  cases x with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hx
      subst hx
      have h0 : Tm.upSub σ 0 = Tm.var 0 := rfl
      rw [h0, subst_upSub_shift]
      exact HasTypeDep.var _ 0 _ rfl
  | succ y =>
      simp only [ctxLookup] at hx
      cases hl : ctxLookup Γ y with
      | none => simp [hl] at hx
      | some A0 =>
          simp [hl] at hx
          subst hx
          have hbase : HasTypeDep env Δ (σ y) (Tm.subst σ A0) := h y A0 hl
          have hshift := hasTypeDep_rename_general (env := env) hEnv hFull hArity
            hOrder (Wk_insert_front (Tm.subst σ A) Δ) hbase
          have hshift' : HasTypeDep env (Tm.subst σ A :: Δ)
              (Tm.shift 1 0 (σ y)) (Tm.shift 1 0 (Tm.subst σ A0)) := by
            simpa [Tm.shift] using hshift
          simpa [Tm.upSub, subst_upSub_shift] using hshift'

/-- The morphism lifts through a telescope of binders, shifting every image. -/
theorem ctxExtendMany_CtxMapDep {env : Env} (hEnv : WellFormedEnv env)
    (hFull : WellFormedEnvFull env) (hArity : EnvIndexArity env)
    (hOrder : EnvBranchOrdered env) (As : List Tm) :
    ∀ {σ : Nat → Tm} {Γ Δ : Ctx}, CtxMapDep env σ Γ Δ →
      CtxMapDep env (Tm.upSubN As.length σ) (ctxExtendMany Γ As)
        (ctxExtendMany Δ (As.map (Tm.subst σ))) := by
  induction As using list_length_induction with
  | _ As ih =>
    intro σ Γ Δ h
    cases As with
    | nil => simpa [ctxExtendMany, Tm.upSubN] using h
    | cons A As =>
      simp only [ctxExtendMany, ctxExtend, List.map_cons, List.length_cons]
      have hlist : (List.map (Tm.shift 1 0) As).map (Tm.subst (Tm.upSub σ))
          = (As.map (Tm.subst σ)).map (Tm.shift 1 0) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro a _
        exact subst_upSub_shift σ a
      rw [← hlist]
      have hm : (List.map (Tm.shift 1 0) As).length < (A :: As).length := by simp
      have hIH := ih (List.map (Tm.shift 1 0) As) hm
        (σ := Tm.upSub σ) (Γ := A :: Γ) (Δ := Tm.subst σ A :: Δ)
        (CtxMapDep.extend hEnv hFull hArity hOrder h)
      simp only [List.length_map] at hIH
      rw [upSubN_upSub] at hIH
      exact hIH

/-- The morphism lifts through the case-motive context, whose index binders
are shifted as they are added. -/
theorem caseMotiveCtx_CtxMapDep {env : Env} (hEnv : WellFormedEnv env)
    (hFull : WellFormedEnvFull env) (hArity : EnvIndexArity env)
    (hOrder : EnvBranchOrdered env) {σ : Nat → Tm} {Γ Δ : Ctx}
    (h : CtxMapDep env σ Γ Δ) {I : Nat} {sig : IndSig}
    (hsig : lookupIndStrict env I = some sig) (args : List Tm)
    (hlen : args.length = sig.params.length + sig.indices.length) :
    CtxMapDep env (Tm.upSubN (sig.indices.length + 1) σ)
      (caseMotiveCtx Γ I sig (args.take sig.params.length))
      (caseMotiveCtx Δ I sig ((args.take sig.params.length).map (Tm.subst σ))) := by
  have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
  have hidx : (sig.indices.map (substParams (args.take sig.params.length))).map
        (Tm.subst σ)
      = sig.indices.map (substParams ((args.take sig.params.length).map (Tm.subst σ))) := by
    rw [List.map_map]
    have h' := sigIndices_subst sig hwf args (by omega) σ
    rw [List.map_map, ← List.map_take] at h'
    exact h'.symm
  have hIdx := ctxExtendMany_CtxMapDep hEnv hFull hArity hOrder
    (sig.indices.map (substParams (args.take sig.params.length))) h
  simp only [List.length_map] at hIdx
  rw [hidx] at hIdx
  have hstep := CtxMapDep.extend
    (A := .ind I ((args.take sig.params.length).map (Tm.shift sig.indices.length 0) ++
      (List.range sig.indices.length).reverse.map Tm.var))
    hEnv hFull hArity hOrder hIdx
  rw [subst_caseScrutType] at hstep
  rw [show Tm.upSubN (sig.indices.length + 1) σ
        = Tm.upSub (Tm.upSubN sig.indices.length σ) from rfl]
  simpa only [caseMotiveCtx, ctxExtend] using hstep

theorem hasTypeDep_subst_general {env : Env} {Γ Δ : Ctx} {σ : Nat → Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (hσ : CtxMapDep env σ Γ Δ)
    {t A : Tm} (h : HasTypeDep env Γ t A) :
    HasTypeDep env Δ (Tm.subst σ t) (Tm.subst σ A) := by
  have key : ∀ {Γ : Ctx} {t A : Tm}, HasTypeDep env Γ t A →
      ∀ (σ : Nat → Tm) (Δ : Ctx), CtxMapDep env σ Γ Δ →
        HasTypeDep env Δ (Tm.subst σ t) (Tm.subst σ A) := by
    intro Γ t A h
    induction h with
    | var Γ x A hx =>
        intro σ Δ hσ
        simpa [Tm.subst] using hσ x A hx
    | sort Γ i =>
        intro σ Δ _
        simpa [Tm.subst] using HasTypeDep.sort (env := env) Δ i
    | pi Γ A B i j hA hB ihA ihB =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasTypeDep env Δ (Tm.subst σ A) (.sort i) := by
          simpa [Tm.subst] using ihA σ Δ hσ
        have h2 : HasTypeDep env (Tm.subst σ A :: Δ) (Tm.subst (Tm.upSub σ) B)
            (.sort j) := by
          simpa [Tm.subst] using ihB (Tm.upSub σ) (Tm.subst σ A :: Δ)
            (CtxMapDep.extend hEnv hFull hArity hOrder hσ)
        exact HasTypeDep.pi Δ (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B) i j h1 h2
    | lam Γ A t B i hA ht ihA iht =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasTypeDep env Δ (Tm.subst σ A) (.sort i) := by
          simpa [Tm.subst] using ihA σ Δ hσ
        have h2 : HasTypeDep env (Tm.subst σ A :: Δ) (Tm.subst (Tm.upSub σ) t)
            (Tm.subst (Tm.upSub σ) B) := by
          simpa [Tm.subst] using iht (Tm.upSub σ) (Tm.subst σ A :: Δ)
            (CtxMapDep.extend hEnv hFull hArity hOrder hσ)
        exact HasTypeDep.lam Δ (Tm.subst σ A) (Tm.subst (Tm.upSub σ) t)
          (Tm.subst (Tm.upSub σ) B) i h1 h2
    | app Γ t u A B ht hu iht ihu =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasTypeDep env Δ (Tm.subst σ t)
            (.pi (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B)) := by
          simpa [Tm.subst] using iht σ Δ hσ
        have h2 : HasTypeDep env Δ (Tm.subst σ u) (Tm.subst σ A) := by
          simpa [Tm.subst] using ihu σ Δ hσ
        rw [subst_subst0]
        exact HasTypeDep.app Δ (Tm.subst σ t) (Tm.subst σ u)
          (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B) h1 h2
    | ind Γ I sig args hsig hlen hargs ihargs =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hparams := sigParams_subst sig hwf args (by omega) σ
        have hidxs := sigIndices_subst sig hwf args (by omega) σ
        have hsplit :
            List.map (substMany (List.map (Tm.subst σ) args)) sig.params ++
              List.map (substParams (List.take sig.params.length
                (List.map (Tm.subst σ) args))) sig.indices
            = List.map (Tm.subst σ)
                (List.map (substMany args) sig.params ++
                  List.map (substParams (List.take sig.params.length args)) sig.indices) := by
          rw [List.map_append, hparams, hidxs]
        refine HasTypeDep.ind Δ I sig (List.map (Tm.subst σ) args) hsig ?_ ?_
        · simp only [List.length_map]; omega
        · intro i a A ha hA
          rw [hsplit, List.getElem?_map] at hA
          rw [List.getElem?_map] at ha
          cases harg : args[i]? with
          | none => simp [harg] at ha
          | some a0 =>
              simp [harg] at ha
              cases htyp : (List.map (substMany args) sig.params ++
                  List.map (substParams (List.take sig.params.length args)) sig.indices)[i]? with
              | none => simp [htyp] at hA
              | some A0 =>
                  simp [htyp] at hA
                  have h1 := ihargs i a0 A0 harg htyp σ Δ hσ
                  cases ha
                  cases hA
                  exact h1
    | rollDep Γ I sig c ctor args hsig hctor hlen hp hct hrec ihp ihct ihrec =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hwfFull : WellFormedSigFull sig :=
          hFull I sig (lookupInd_of_lookupIndStrict hsig)
        have hmem : ctor ∈ sig.ctors := mem_ctors_of_lookupCtor hctor
        have hlen' : List.length (List.map (Tm.subst σ) args) =
            sig.params.length + ctor.paramTys.length + ctor.recArgs.length := by
          simp only [List.length_map]; omega
        have hgoal : List.map (Tm.subst σ)
              (List.take sig.params.length args ++ List.map (substMany args) ctor.indices)
            = List.take sig.params.length (List.map (Tm.subst σ) args) ++
                List.map (substMany (List.map (Tm.subst σ) args)) ctor.indices := by
          rw [List.map_append, List.map_take, List.map_map]
          congr 1
          apply List.map_congr_left
          intro d hd
          exact (substMany_subst_of_wellScoped σ args d
            (by rw [hlen]; exact (hwfFull.2.2 ctor hmem).2.1 d hd)).symm
        rw [hgoal]
        refine HasTypeDep.rollDep Δ I sig c ctor (List.map (Tm.subst σ) args)
          hsig hctor hlen' ?_ ?_ ?_
        · intro i a A ha hA
          have hpEq := sigParams_subst sig hwf args (by omega) σ
          rw [hpEq, List.getElem?_map] at hA
          rw [← List.map_take, List.getElem?_map] at ha
          cases harg : (List.take sig.params.length args)[i]? with
          | none => rw [harg] at ha; simp at ha
          | some a0 =>
              rw [harg] at ha
              simp only [Option.map_some, Option.some.injEq] at ha
              cases htyp : (List.map (substMany args) sig.params)[i]? with
              | none => rw [htyp] at hA; simp at hA
              | some A0 =>
                  rw [htyp] at hA
                  simp only [Option.map_some, Option.some.injEq] at hA
                  have h1 := ihp i a0 A0 harg htyp σ Δ hσ
                  rw [ha] at h1
                  rw [hA] at h1
                  exact h1
        · intro i a A ha hA
          have htEq := ctorParams_subst hwf hctor args hlen σ
          rw [htEq, List.getElem?_map] at hA
          rw [← List.map_drop, ← List.map_take, List.getElem?_map] at ha
          cases harg : (List.take ctor.paramTys.length
              (List.drop sig.params.length args))[i]? with
          | none => rw [harg] at ha; simp at ha
          | some a0 =>
              rw [harg] at ha
              simp only [Option.map_some, Option.some.injEq] at ha
              cases htyp : (List.map (substMany args) ctor.paramTys)[i]? with
              | none => rw [htyp] at hA; simp at hA
              | some A0 =>
                  rw [htyp] at hA
                  simp only [Option.map_some, Option.some.injEq] at hA
                  have h1 := ihct i a0 A0 harg htyp σ Δ hσ
                  rw [ha] at h1
                  rw [hA] at h1
                  exact h1
        · intro i r idxs hr hidx
          rw [← List.map_drop, ← List.map_drop, List.getElem?_map] at hr
          cases harg : (List.drop ctor.paramTys.length
              (List.drop sig.params.length args))[i]? with
          | none => rw [harg] at hr; simp at hr
          | some r0 =>
              rw [harg] at hr
              simp only [Option.map_some, Option.some.injEq] at hr
              have h1 := ihrec i r0 idxs harg hidx σ Δ hσ
              have hidxMap : List.map (Tm.subst σ)
                    (List.take sig.params.length args ++ List.map (substMany args) idxs)
                  = List.take sig.params.length (List.map (Tm.subst σ) args) ++
                      List.map (substMany (List.map (Tm.subst σ) args)) idxs := by
                rw [List.map_append, List.map_take, List.map_map]
                congr 1
                apply List.map_congr_left
                intro t ht
                exact (substMany_subst_of_wellScoped σ args t
                  (((wellFormedSig_ctor hwf hctor).2.2 idxs
                    (List.mem_iff_getElem?.mpr ⟨i, hidx⟩) t ht).mono (by omega))).symm
              have h1' : HasTypeDep env Δ (Tm.subst σ r0)
                  (.ind I (List.take sig.params.length (List.map (Tm.subst σ) args) ++
                    List.map (substMany (List.map (Tm.subst σ) args)) idxs)) := by
                simpa [Tm.subst, hidxMap] using h1
              rw [hr] at h1'
              exact h1'
    | caseDep Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch
        ihscrut ihmotive ihbranch =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have hlist : lookupInd env I = some sig := lookupInd_of_lookupIndStrict hsig
        have hwf : WellFormedSig sig := hEnv I sig hlist
        have hsigArity : SigIndexArity sig := hArity I sig hlist
        have hlen' : List.length (List.map (Tm.subst σ) args)
            = sig.params.length + sig.indices.length := by
          simp only [List.length_map]; omega
        have hscrut' : HasTypeDep env Δ (Tm.subst σ scrut)
            (.ind I (List.map (Tm.subst σ) args)) := by
          simpa [Tm.subst] using ihscrut σ Δ hσ
        have hmotive' : HasTypeDep env
            (caseMotiveCtx Δ I sig
              (List.take sig.params.length (List.map (Tm.subst σ) args)))
            (Tm.subst (Tm.upSubN (n + 1) σ) C) (.sort i) := by
          have hm : CtxMapDep env (Tm.upSubN (n + 1) σ)
              (caseMotiveCtx Γ I sig (List.take sig.params.length args))
              (caseMotiveCtx Δ I sig
                (List.take sig.params.length (List.map (Tm.subst σ) args))) := by
            have h' := caseMotiveCtx_CtxMapDep hEnv hFull hArity hOrder hσ hsig args hlen
            rw [← hn] at h'
            rwa [List.map_take] at h'
          simpa [Tm.subst] using ihmotive (Tm.upSubN (n + 1) σ) _ hm
        have hbrs' : List.length (List.map (Tm.subst σ) brs) = sig.ctors.length := by
          simp only [List.length_map]; omega
        have hxslen : ([scrut] ++ List.reverse (List.drop sig.params.length args)).length
            = n + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_reverse, List.length_drop]
          omega
        have hxsmap :
            List.map (Tm.subst σ)
                ([scrut] ++ List.reverse (List.drop sig.params.length args))
              = [Tm.subst σ scrut] ++
                  List.reverse (List.drop sig.params.length (List.map (Tm.subst σ) args)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse,
            List.map_drop]
        rw [subst_substMany, hxslen, hxsmap]
        refine HasTypeDep.caseDep Δ I n sig (Tm.subst σ scrut)
          (Tm.subst (Tm.upSubN (n + 1) σ) C) (List.map (Tm.subst σ) brs) i
          (List.map (Tm.subst σ) args) hsig hn hlen' hscrut' hmotive' hbrs' ?_
        intro c ctor br' hctor hbr'
        obtain ⟨br, hbr, hbrEq⟩ := branch_map hbr'
        have hb' := ihbranch c ctor br hctor hbr σ Δ hσ
        have hmem : ctor ∈ sig.ctors := mem_ctors_of_lookupCtor hctor
        have hsc : BranchRawScoped sig.params.length
            (branchRawTys I sig.params.length ctor) 0 := hOrder I sig hlist ctor hmem
        have hidxTor : ∀ k ∈ ctor.indices, WellScoped sig.params.length k :=
          (wellFormedSig_ctor hwf hctor).2.1
        have hbpi := branchPi_subst (I := I) (c := c) (ctor := ctor)
          (P := sig.params.length) (params := List.take sig.params.length args)
          (C := C) (σ := σ) (by simp only [List.length_take]; omega) hsc hidxTor
        rw [hbpi] at hb'
        have harity : ctor.indices.length = sig.indices.length :=
          hsigArity c ctor hctor
        rw [List.map_take, harity, ← hn] at hb'
        rw [← hbrEq]
        exact hb'
  exact key h σ Δ hσ

end Transport.Mltt.Dependent
