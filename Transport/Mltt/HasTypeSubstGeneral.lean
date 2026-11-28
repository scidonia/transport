import Transport.Mltt.CtxMapExtend

/-!
# Substitution for the old indexed typing judgment

`HasType` keeps the parameter-only constructor result-index convention.  This
file proves that a typed context morphism transports a derivation across
substitution: substituting every term of a derivation by `σ` gives a derivation
in the image context at the substituted term and type.

The inductive-family rules use the telescope invariant `WellFormedSig` and the
uniform constructor result-index arity `EnvIndexArity`; the `case` rule extends
the context morphism through the motive context, whose telescopes are the
family indices and the scrutinee type.

The parameter-only convention appears in `ctorIndices_subst`: a constructor's
result indices are scoped by the parameter telescope alone, so only the data
parameters are substituted before they are read.
-/

namespace Transport.Mltt

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Subst

/-! ### Substitution under `n` binders -/

theorem upSubN_lt (m : Nat) (σ : Nat → Tm) {x : Nat} (h : x < m) :
    Tm.upSubN m σ x = Tm.var x := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
      rw [Tm.upSubN]
      cases x with
      | zero => rfl
      | succ y =>
          have hy : y < m := by omega
          simp only [Tm.upSub]
          rw [ih hy]
          simp [Tm.shift, Tm.rename, Tm.shiftSub]

theorem shift_shift_gen (d e : Nat) (t : Tm) :
    Tm.shift d 0 (Tm.shift e 0 t) = Tm.shift (d + e) 0 t := by
  simp only [Tm.shift]
  rw [rename_comp]
  congr 1
  funext x
  simp only [Tm.shiftSub, Nat.not_lt_zero, ite_false]
  omega

theorem shiftSub_zero_zero : Tm.shiftSub 0 0 = id := by
  funext x
  simp [Tm.shiftSub]

theorem shift_zero_gen (t : Tm) : Tm.shift 0 0 t = t := by
  simp only [Tm.shift, shiftSub_zero_zero]
  exact rename_id t

theorem upSubN_ge (m : Nat) (σ : Nat → Tm) {x : Nat} (h : m ≤ x) :
    Tm.upSubN m σ x = Tm.shift m 0 (σ (x - m)) := by
  induction m generalizing x with
  | zero => simp [Tm.upSubN, shift_zero_gen]
  | succ m ih =>
      rw [Tm.upSubN]
      cases x with
      | zero => omega
      | succ y =>
          have hy : m ≤ y := by omega
          simp only [Tm.upSub]
          rw [ih hy]
          rw [shift_shift_gen]
          have ht : y - m = y + 1 - (m + 1) := by omega
          rw [ht]
          congr 1
          omega

theorem upSubN_upSub (d : Nat) (σ : Nat → Tm) :
    Tm.upSubN d (Tm.upSub σ) = Tm.upSubN (d + 1) σ := by
  induction d with
  | zero => rfl
  | succ d ih =>
      show Tm.upSub (Tm.upSubN d (Tm.upSub σ))
        = Tm.upSub (Tm.upSubN (Nat.succ d) σ)
      rw [ih]

theorem subst_shiftN (τ : Nat → Tm) (m : Nat) (A : Tm) :
    Tm.subst τ (Tm.shift m 0 A) = Tm.subst (fun x => τ (x + m)) A := by
  simp only [Tm.shift]
  rw [subst_rename]
  have hf : (fun x => τ (Tm.shiftSub m 0 x)) = (fun x => τ (x + m)) := by
    funext x
    simp [Tm.shiftSub]
  rw [hf]

theorem subst_upSubN_shift (σ : Nat → Tm) (m : Nat) (t : Tm) :
    Tm.subst (Tm.upSubN m σ) (Tm.shift m 0 t) = Tm.shift m 0 (Tm.subst σ t) := by
  induction m generalizing t with
  | zero => simp [Tm.upSubN, shift_zero_gen]
  | succ m ih =>
      have h1 : Tm.upSubN (m + 1) σ = Tm.upSub (Tm.upSubN m σ) := rfl
      have h2 : Tm.shift (m + 1) 0 t = Tm.shift 1 0 (Tm.shift m 0 t) := by
        rw [shift_shift_gen]
        congr 1
        omega
      rw [h1, h2, subst_upSub_shift, ih, shift_shift_gen]
      congr 1
      omega

/-! ### Substituting under a `substMany` -/

theorem subst_substFun (σ : Nat → Tm) (xs : List Tm) (x : Nat) :
    Tm.subst σ (substFun xs x)
      = Tm.subst (substFun (xs.map (Tm.subst σ))) (Tm.upSubN xs.length σ x) := by
  cases hget : xs[x]? with
  | some u =>
      have hx : x < xs.length := by
        by_cases h : x < xs.length
        · exact h
        · have hn : xs[x]? = none := List.getElem?_eq_none (by omega)
          rw [hn] at hget
          simp at hget
      have h1 : substFun xs x = u := by
        simp [substFun, hget]
      have h2 : substFun (xs.map (Tm.subst σ)) x = Tm.subst σ u := by
        simp [substFun, List.getElem?_map, hget]
      rw [h1, upSubN_lt xs.length σ hx]
      simp only [Tm.subst]
      exact h2.symm
  | none =>
      have hx : xs.length ≤ x := by
        by_cases h : xs.length ≤ x
        · exact h
        · have hs : xs[x]? = some xs[x] := List.getElem?_eq_getElem (by omega)
          rw [hs] at hget
          simp at hget
      have h1 : substFun xs x = Tm.var (x - xs.length) := by
        simp [substFun, hget]
      rw [h1]
      simp only [Tm.subst]
      rw [upSubN_ge xs.length σ hx, subst_shiftN]
      have hfun : (fun k => substFun (xs.map (Tm.subst σ)) (k + xs.length))
          = Tm.var := by
        funext k
        simp only [substFun]
        have hnone : (xs.map (Tm.subst σ))[k + xs.length]? = none :=
          List.getElem?_eq_none (by simp only [List.length_map]; omega)
        rw [hnone]
        simp only [List.length_map]
        congr 1
        omega
      rw [hfun, subst_var]

/-- Substituting above a `substMany` lifts the substitution under the
argument list's binders. -/
theorem subst_substMany (σ : Nat → Tm) (xs : List Tm) (t : Tm) :
    Tm.subst σ (substMany xs t)
      = substMany (xs.map (Tm.subst σ)) (Tm.subst (Tm.upSubN xs.length σ) t) := by
  calc
    Tm.subst σ (substMany xs t)
        = Tm.subst σ (Tm.subst (substFun xs) t) := by rw [substMany_eq_subst]
    _ = Tm.subst (fun x => Tm.subst σ (substFun xs x)) t :=
          subst_subst σ (substFun xs) t
    _ = Tm.subst (fun x => Tm.subst (substFun (xs.map (Tm.subst σ)))
          (Tm.upSubN xs.length σ x)) t := by
          congr 1
          funext x
          exact subst_substFun σ xs x
    _ = Tm.subst (substFun (xs.map (Tm.subst σ)))
          (Tm.subst (Tm.upSubN xs.length σ) t) :=
          (subst_subst (substFun (xs.map (Tm.subst σ)))
            (Tm.upSubN xs.length σ) t).symm
    _ = substMany (xs.map (Tm.subst σ)) (Tm.subst (Tm.upSubN xs.length σ) t) := by
          rw [substMany_eq_subst]

/-! ### Substitution through the signature telescopes -/

theorem substParams_subst_of_wellScoped (σ : Nat → Tm) (xs : List Tm) (t : Tm)
    (h : WellScoped xs.length t) :
    substParams (List.map (Tm.subst σ) xs) t = Tm.subst σ (substParams xs t) := by
  unfold substParams
  rw [← List.map_reverse]
  exact substMany_subst_of_wellScoped σ xs.reverse t (by simpa using h)

theorem sigParams_subst (sig : IndSig) (h : WellFormedSig sig) (args : List Tm)
    (hlen : sig.params.length ≤ args.length) (σ : Nat → Tm) :
    List.map (substMany (List.map (Tm.subst σ) args)) sig.params
      = List.map (Tm.subst σ) (List.map (substMany args) sig.params) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  exact substMany_subst_of_wellScoped σ args p ((h.1 p hp).mono hlen)

theorem sigIndices_subst (sig : IndSig) (h : WellFormedSig sig) (args : List Tm)
    (hlen : sig.params.length ≤ args.length) (σ : Nat → Tm) :
    List.map (substParams (List.take sig.params.length (List.map (Tm.subst σ) args)))
        sig.indices
      = List.map (Tm.subst σ)
          (List.map (substParams (List.take sig.params.length args)) sig.indices) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro d hd
  have htake : (List.take sig.params.length args).length = sig.params.length := by
    rw [List.length_take, Nat.min_eq_left hlen]
  rw [← List.map_take]
  exact substParams_subst_of_wellScoped σ (List.take sig.params.length args) d (by
    rw [htake]
    exact h.2.1 d hd)

theorem ctorParams_subst {sig : IndSig} (h : WellFormedSig sig) {c : Nat}
    {ctor : CtorSig} (hc : lookupCtor sig c = some ctor) (args : List Tm)
    (hlen : args.length = sig.params.length + ctor.paramTys.length + ctor.recArgs.length)
    (σ : Nat → Tm) :
    List.map (substMany (List.map (Tm.subst σ) args)) ctor.paramTys
      = List.map (Tm.subst σ) (List.map (substMany args) ctor.paramTys) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  exact substMany_subst_of_wellScoped σ args p
    (((wellFormedSig_ctor h hc).1 p hp).mono (by omega))

theorem ctorIndices_subst {sig : IndSig} (h : WellFormedSig sig) {c : Nat}
    {ctor : CtorSig} (hc : lookupCtor sig c = some ctor) (args : List Tm)
    (hlen : sig.params.length ≤ args.length) (σ : Nat → Tm) :
    List.map (substParams (List.take sig.params.length (List.map (Tm.subst σ) args)))
        ctor.indices
      = List.map (Tm.subst σ)
          (List.map (substParams (List.take sig.params.length args)) ctor.indices) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro d hd
  have htake : (List.take sig.params.length args).length = sig.params.length := by
    rw [List.length_take, Nat.min_eq_left hlen]
  rw [← List.map_take]
  exact substParams_subst_of_wellScoped σ (List.take sig.params.length args) d (by
    rw [htake]
    exact (wellFormedSig_ctor h hc).2.1 d hd)

/-! ### The case-motive context -/

theorem subst_caseScrutType (σ : Nat → Tm) (I n : Nat) (params : List Tm) :
    Tm.subst (Tm.upSubN n σ)
        (.ind I (params.map (Tm.shift n 0) ++ (List.range n).reverse.map Tm.var))
      = .ind I ((params.map (Tm.subst σ)).map (Tm.shift n 0) ++
          (List.range n).reverse.map Tm.var) := by
  simp only [Tm.subst, List.map_append, List.map_map]
  rw [show List.map (Tm.subst (Tm.upSubN n σ) ∘ Tm.shift n 0) params
        = List.map (Tm.shift n 0 ∘ Tm.subst σ) params from by
      apply List.map_congr_left
      intro p _
      exact subst_upSubN_shift σ n p]
  rw [show List.map (Tm.subst (Tm.upSubN n σ) ∘ Tm.var) (List.range n).reverse
        = List.map Tm.var (List.range n).reverse from by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, Tm.subst]
      rw [upSubN_lt (m := n) σ (by simpa using hj)]]

theorem ctxExtendMany_CtxMap {env : Env} (hEnv : WellFormedEnv env)
    (hArity : EnvIndexArity env) (As : List Tm) :
    ∀ {σ : Nat → Tm} {Γ Δ : Ctx}, CtxMap env σ Γ Δ →
      CtxMap env (Tm.upSubN As.length σ) (ctxExtendMany Γ As)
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
        (CtxMap.extend hEnv hArity h)
      simp only [List.length_map] at hIH
      rw [upSubN_upSub] at hIH
      exact hIH

theorem caseMotiveCtx_CtxMap {env : Env} (hEnv : WellFormedEnv env)
    (hArity : EnvIndexArity env) {σ : Nat → Tm} {Γ Δ : Ctx}
    (h : CtxMap env σ Γ Δ) {I : Nat} {sig : IndSig}
    (hsig : lookupIndStrict env I = some sig) (args : List Tm)
    (hlen : args.length = sig.params.length + sig.indices.length) :
    CtxMap env (Tm.upSubN (sig.indices.length + 1) σ)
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
  have hIdx := ctxExtendMany_CtxMap hEnv hArity
    (sig.indices.map (substParams (args.take sig.params.length))) h
  simp only [List.length_map] at hIdx
  rw [hidx] at hIdx
  have hstep := CtxMap.extend
    (A := .ind I ((args.take sig.params.length).map (Tm.shift sig.indices.length 0) ++
      (List.range sig.indices.length).reverse.map Tm.var))
    hEnv hArity hIdx
  rw [subst_caseScrutType] at hstep
  rw [show Tm.upSubN (sig.indices.length + 1) σ
        = Tm.upSub (Tm.upSubN sig.indices.length σ) from rfl]
  simpa only [caseMotiveCtx, ctxExtend] using hstep

/-! ### General substitution -/

theorem hasType_subst_general {env : Env} {Γ Δ : Ctx} {σ : Nat → Tm}
    (hEnv : WellFormedEnv env) (hArity : EnvIndexArity env)
    (hσ : CtxMap env σ Γ Δ)
    {t A : Tm} (h : HasType env Γ t A) :
    HasType env Δ (Tm.subst σ t) (Tm.subst σ A) := by
  have key : ∀ {Γ : Ctx} {t A : Tm}, HasType env Γ t A →
      ∀ (σ : Nat → Tm) (Δ : Ctx), CtxMap env σ Γ Δ →
        HasType env Δ (Tm.subst σ t) (Tm.subst σ A) := by
    intro Γ t A h
    induction h with
    | var Γ x A hx =>
        intro σ Δ hσ
        simpa [Tm.subst] using hσ x A hx
    | sort Γ i =>
        intro σ Δ _
        simpa [Tm.subst] using HasType.sort (env := env) Δ i
    | pi Γ A B i j hA hB ihA ihB =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasType env Δ (Tm.subst σ A) (.sort i) := by
          simpa [Tm.subst] using ihA σ Δ hσ
        have h2 : HasType env (Tm.subst σ A :: Δ) (Tm.subst (Tm.upSub σ) B)
            (.sort j) := by
          simpa [Tm.subst] using ihB (Tm.upSub σ) (Tm.subst σ A :: Δ)
            (CtxMap.extend hEnv hArity hσ)
        exact HasType.pi Δ (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B) i j h1 h2
    | lam Γ A t B i hA ht ihA iht =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasType env Δ (Tm.subst σ A) (.sort i) := by
          simpa [Tm.subst] using ihA σ Δ hσ
        have h2 : HasType env (Tm.subst σ A :: Δ) (Tm.subst (Tm.upSub σ) t)
            (Tm.subst (Tm.upSub σ) B) := by
          simpa [Tm.subst] using iht (Tm.upSub σ) (Tm.subst σ A :: Δ)
            (CtxMap.extend hEnv hArity hσ)
        exact HasType.lam Δ (Tm.subst σ A) (Tm.subst (Tm.upSub σ) t)
          (Tm.subst (Tm.upSub σ) B) i h1 h2
    | app Γ t u A B ht hu iht ihu =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have h1 : HasType env Δ (Tm.subst σ t)
            (.pi (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B)) := by
          simpa [Tm.subst] using iht σ Δ hσ
        have h2 : HasType env Δ (Tm.subst σ u) (Tm.subst σ A) := by
          simpa [Tm.subst] using ihu σ Δ hσ
        rw [subst_subst0]
        exact HasType.app Δ (Tm.subst σ t) (Tm.subst σ u)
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
        refine HasType.ind Δ I sig (List.map (Tm.subst σ) args) hsig ?_ ?_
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
    | roll Γ I sig c ctor args hsig hctor hlen hparams hctys hrec ihparams ihctys ihrec =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hlen' : List.length (List.map (Tm.subst σ) args) =
            sig.params.length + ctor.paramTys.length + ctor.recArgs.length := by
          simp only [List.length_map]; omega
        have hidxeq :
            List.map (Tm.subst σ)
                (List.take sig.params.length args ++
                  List.map (substParams (List.take sig.params.length args)) ctor.indices)
              = List.take sig.params.length (List.map (Tm.subst σ) args) ++
                  List.map (substParams (List.take sig.params.length
                    (List.map (Tm.subst σ) args))) ctor.indices := by
          rw [List.map_append, List.map_take]
          congr 1
          exact (ctorIndices_subst hwf hctor args (by omega) σ).symm
        rw [hidxeq]
        refine HasType.roll Δ I sig c ctor (List.map (Tm.subst σ) args) hsig hctor hlen' ?_ ?_ ?_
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
                  have h1 := ihparams i a0 A0 harg htyp σ Δ hσ
                  rw [ha] at h1
                  rw [hA] at h1
                  exact h1
        · intro i a A ha hA
          have htEq := ctorParams_subst hwf hctor args hlen σ
          rw [htEq, List.getElem?_map] at hA
          rw [← List.map_drop, ← List.map_take, List.getElem?_map] at ha
          cases harg : (List.take ctor.paramTys.length (List.drop sig.params.length args))[i]? with
          | none => rw [harg] at ha; simp at ha
          | some a0 =>
              rw [harg] at ha
              simp only [Option.map_some, Option.some.injEq] at ha
              cases htyp : (List.map (substMany args) ctor.paramTys)[i]? with
              | none => rw [htyp] at hA; simp at hA
              | some A0 =>
                  rw [htyp] at hA
                  simp only [Option.map_some, Option.some.injEq] at hA
                  have h1 := ihctys i a0 A0 harg htyp σ Δ hσ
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
              have hidxMap :
                  List.map (Tm.subst σ)
                      (List.take sig.params.length args ++
                        List.map (substMany args) idxs)
                    = List.take sig.params.length (List.map (Tm.subst σ) args) ++
                        List.map (substMany (List.map (Tm.subst σ) args)) idxs := by
                rw [List.map_append, List.map_take, List.map_map]
                congr 1
                apply List.map_congr_left
                intro t ht
                exact (substMany_subst_of_wellScoped σ args t
                  (((wellFormedSig_ctor hwf hctor).2.2 idxs
                    (List.mem_iff_getElem?.mpr ⟨i, hidx⟩) t ht).mono (by omega))).symm
              have h1' : HasType env Δ (Tm.subst σ r0)
                  (.ind I (List.take sig.params.length (List.map (Tm.subst σ) args) ++
                    List.map (substMany (List.map (Tm.subst σ) args)) idxs)) := by
                simpa [Tm.subst, hidxMap] using h1
              rw [hr] at h1'
              exact h1'
    | case Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch
        ihscrut ihmotive ihbranch =>
        intro σ Δ hσ
        simp only [Tm.subst]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hsigArity : SigIndexArity sig :=
          hArity I sig (lookupInd_of_lookupIndStrict hsig)
        have hlen' : List.length (List.map (Tm.subst σ) args) =
            sig.params.length + sig.indices.length := by
          simp only [List.length_map]; omega
        have hscrut' : HasType env Δ (Tm.subst σ scrut)
            (.ind I (List.map (Tm.subst σ) args)) := by
          simpa [Tm.subst] using ihscrut σ Δ hσ
        have hmotive' : HasType env
            (caseMotiveCtx Δ I sig
              (List.take sig.params.length (List.map (Tm.subst σ) args)))
            (Tm.subst (Tm.upSubN (n + 1) σ) C) (.sort i) := by
          have hm : CtxMap env (Tm.upSubN (n + 1) σ)
              (caseMotiveCtx Γ I sig (List.take sig.params.length args))
              (caseMotiveCtx Δ I sig
                (List.take sig.params.length (List.map (Tm.subst σ) args))) := by
            have h' := caseMotiveCtx_CtxMap hEnv hArity hσ hsig args (by omega)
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
        refine HasType.case Δ I n sig (Tm.subst σ scrut)
          (Tm.subst (Tm.upSubN (n + 1) σ) C) (List.map (Tm.subst σ) brs) i
          (List.map (Tm.subst σ) args) hsig hn hlen' hscrut' hmotive' hbrs' ?_
        intro c ctor br hctor hbr hpTys hrecTys
        obtain ⟨br0, hbr0, hbrEq⟩ := branch_map hbr
        have h1 := ihbranch c ctor br0 hctor hbr0 hpTys hrecTys σ Δ hσ
        rw [subst_substMany] at h1
        have hyslen : ([Tm.roll I c (List.take sig.params.length args)] ++
            List.reverse (List.map (substParams (List.take sig.params.length args))
              ctor.indices)).length = n + 1 := by
          rw [List.length_append, List.length_reverse]
          have harity := hsigArity c ctor hctor
          simp only [List.length_cons, List.length_nil, List.length_map]
          omega
        rw [hyslen] at h1
        have hysmap :
            List.map (Tm.subst σ)
                ([Tm.roll I c (List.take sig.params.length args)] ++
                  List.reverse (List.map (substParams (List.take sig.params.length args))
                    ctor.indices))
              = [Tm.roll I c (List.take sig.params.length (List.map (Tm.subst σ) args))] ++
                  List.reverse (List.map
                    (substParams (List.take sig.params.length (List.map (Tm.subst σ) args)))
                    ctor.indices) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse]
          congr 1
          · simp only [Tm.subst, List.map_take]
          · congr 1
            exact (ctorIndices_subst hwf hctor args (by omega) σ).symm
        rw [hysmap] at h1
        rw [← hbrEq]
        exact h1
  exact key h σ Δ hσ

end Transport.Mltt
