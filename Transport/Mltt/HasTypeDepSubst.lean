import Transport.Mltt.BranchPiSubst
import Transport.Mltt.HasTypeSubstGeneral

set_option linter.deprecated false

/-!
# Substitution for dependent elimination

`HasTypeDep` adds the dependent `roll` and `case` rules to `HasType`.  This
file shows that a typed context morphism `CtxMap env σ Γ Δ` transports a
derivation across substitution: substituting every term by `σ` gives a
derivation in `Δ` at the substituted term and type.

The embedded `HasType` derivation is handled by `hasType_subst_general`.  The
`rollDep` rule substitutes the whole argument list into the constructor result
indices, so `WellFormedEnvFull` scopes those indices and lets the argument-list
equality go through.  The `caseDep` rule lifts the substitution through the
case-motive context with `caseMotiveCtx_CtxMap`, and rewrites each branch's
`branchPi` telescope with `branchPi_subst`, which is where the branch-ordering
invariant `EnvBranchOrdered` and the result-index arity `EnvIndexArity` enter.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Subst
open Transport.Mltt.Conventions

theorem hasTypeDep_subst_general {env : Env} {Γ Δ : Ctx} {σ : Nat → Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (hσ : CtxMap env σ Γ Δ)
    {t A : Tm} (h : HasTypeDep env Γ t A) :
    HasTypeDep env Δ (Tm.subst σ t) (Tm.subst σ A) := by
  have key : ∀ {Γ : Ctx} {t A : Tm}, HasTypeDep env Γ t A →
      ∀ (σ : Nat → Tm) (Δ : Ctx), CtxMap env σ Γ Δ →
        HasTypeDep env Δ (Tm.subst σ t) (Tm.subst σ A) := by
    intro Γ t A h
    induction h with
    | ofHasType h' =>
        intro σ Δ hσ
        exact HasTypeDep.ofHasType (hasType_subst_general hEnv hArity hσ h')
    | var Γ x A hx =>
        intro σ Δ hσ
        simpa [Tm.subst] using HasTypeDep.ofHasType (hσ x A hx)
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
            (CtxMap.extend hEnv hArity hσ)
        exact HasTypeDep.pi Δ (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B) i j h1 h2
    | lam Γ A t B i hA ht ihA iht =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasTypeDep env Δ (Tm.subst σ A) (.sort i) := by
          simpa [Tm.subst] using ihA σ Δ hσ
        have h2 : HasTypeDep env (Tm.subst σ A :: Δ) (Tm.subst (Tm.upSub σ) t)
            (Tm.subst (Tm.upSub σ) B) := by
          simpa [Tm.subst] using iht (Tm.upSub σ) (Tm.subst σ A :: Δ)
            (CtxMap.extend hEnv hArity hσ)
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
          have hm : CtxMap env (Tm.upSubN (n + 1) σ)
              (caseMotiveCtx Γ I sig (List.take sig.params.length args))
              (caseMotiveCtx Δ I sig
                (List.take sig.params.length (List.map (Tm.subst σ) args))) := by
            have h' := caseMotiveCtx_CtxMap hEnv hArity hσ hsig args hlen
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
