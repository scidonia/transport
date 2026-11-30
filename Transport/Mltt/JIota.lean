import Transport.Mltt.J
import Transport.Mltt.CaseIota
import Transport.Mltt.HasTypeSubstGeneral

/-!
# The J/`refl` computation instance

`J_has_type_proof` types the raw `jTerm` at `jResult`.  Its scrutinee is the
variable `var 0`, so the term is not an iota redex.  This file instantiates the
`ctxJ` telescope at the `refl` roll and records the resulting computation.

The context `ctxJ` is a J telescope in which

* `var 5` is the small type `A`,
* `var 4` is the point `x`,
* `var 1` is the point `y`,
* `var 0` is a proof `p : Eq A x y`,
* `var 3` is the motive family `P : (y : A) → Eq A x y → Sort`,
* `var 2` is the branch `d : P x (refl A x)`.

The substitution `jSigma` replaces `p` by `refl A x` and `y` by `x`.  Its
`CtxMap` instance then transports `J_has_type_proof` along the substitution, so
the instantiated case has a `refl` scrutinee.  `caseIota_preserves_hasType`
finally types the iota reduct, the `d` branch, at the same type.
-/

namespace Transport.Mltt

open Transport.Mltt.Scoped

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option maxHeartbeats 2000000

/-- The chosen instantiation of the `ctxJ` telescope: the proof variable is
`refl (var 5) (var 4)`, the second point is `var 4`, and every other variable is
kept. -/
private def jSigma : Nat → Tm
  | 0 => refl (.var 5) (.var 4)
  | 1 => .var 4
  | k + 2 => .var (k + 2)

/-- The instantiated J term, whose scrutinee is the `refl` roll. -/
def jIotaTerm : Tm :=
  .case 0 1 (.roll 0 0 [.var 5, .var 4]) jMotive [.var 2]

/-- The type of the instantiated J term, i.e. the motive at `x` and
`refl A x`. -/
def jIotaType : Tm :=
  .app (.app (.var 3) (.var 4)) (.roll 0 0 [.var 5, .var 4])

/-! ### Signature facts for `Eq` -/

private theorem lookupIndStrict_Eq_sig_zero :
    lookupIndStrict [Eq_sig] 0 = some Eq_sig := by
  simp [lookupIndStrict, lookupInd, lookup, Eq_sig, strictlyPositive, occursInd,
    occursIndFuel, Tm.size, List.any, List.all]

private theorem envBranchOrdered_Eq : EnvBranchOrdered [Eq_sig] := by
  intro I sig h ctor hc
  cases I with
  | zero =>
      have hI : lookupInd [Eq_sig] 0 = some Eq_sig := rfl
      rw [hI] at h
      injection h with hs
      subst hs
      simp [Eq_sig] at hc
      subst hc
      simp [BranchRawScoped, branchRawTys, Eq_sig]
  | succ I => simp [lookupInd, lookup] at h

private def jCtor0 : CtorSig :=
  { paramTys := [], recArgs := [], indices := [Tm.var 1] }

private theorem lookupCtor_Eq_sig_zero : lookupCtor Eq_sig 0 = some jCtor0 := by
  simp [lookupCtor, lookup, Eq_sig, jCtor0]

/-! ### The `ctxJ` lookups -/

private theorem ctxLookup_ctxJ_zero :
    ctxLookup ctxJ 0 = some (Tm.ind 0 [Tm.var 5, Tm.var 4, Tm.var 1]) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_one : ctxLookup ctxJ 1 = some (Tm.var 5) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_two :
    ctxLookup ctxJ 2
      = some (Tm.app (Tm.app (Tm.var 3) (Tm.var 4))
          (Tm.roll 0 0 [Tm.var 5, Tm.var 4])) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_three :
    ctxLookup ctxJ 3
      = some (Tm.pi (Tm.var 5)
          (Tm.pi (Tm.ind 0 [Tm.var 6, Tm.var 5, Tm.var 0]) (Tm.sort 0))) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_four : ctxLookup ctxJ 4 = some (Tm.var 5) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_five : ctxLookup ctxJ 5 = some (Tm.sort 0) := by
  simp [ctxLookup, ctxJ, eqTy, refl, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem ctxLookup_ctxJ_six_add (k : Nat) :
    ctxLookup ctxJ (6 + k) = none := by
  rw [show 6 + k =
    Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k))))) by omega]
  rfl

/-! ### The `refl` roll is typed at its `Eq` instance -/

private theorem refl_five_four_hasType :
    HasType [Eq_sig] ctxJ (refl (.var 5) (.var 4))
      (Tm.ind 0 [Tm.var 5, Tm.var 4, Tm.var 4]) := by
  have hraw :
      HasType [Eq_sig] ctxJ (.roll 0 0 [Tm.var 5, Tm.var 4])
        (Tm.ind 0
          (List.take Eq_sig.params.length [Tm.var 5, Tm.var 4] ++
            List.map (substMany [Tm.var 5, Tm.var 4]) jCtor0.indices)) := by
    refine HasType.roll (Γ := ctxJ) (I := 0) (sig := Eq_sig) (c := 0)
      (ctor := jCtor0) (args := [Tm.var 5, Tm.var 4])
      lookupIndStrict_Eq_sig_zero lookupCtor_Eq_sig_zero ?_ ?_ ?_ ?_
    · simp [Eq_sig, jCtor0]
    · intro i a A ha hA
      cases i with
      | zero =>
          simp [Eq_sig, substMany, Tm.subst, List.take] at ha hA
          cases ha
          cases hA
          exact HasType.var ctxJ 5 (.sort 0) ctxLookup_ctxJ_five
      | succ i =>
          cases i with
          | zero =>
              simp [Eq_sig, substMany, Tm.subst, List.take] at ha hA
              cases ha
              cases hA
              exact HasType.var ctxJ 4 (.var 5) ctxLookup_ctxJ_four
          | succ i => simp [Eq_sig, List.take] at ha
    · intro i a A ha _
      simp [jCtor0] at ha
    · intro i r idxs _ hidx
      simp [jCtor0] at hidx
  simpa only [refl, jCtor0, Eq_sig, substMany, Tm.subst, List.length,
    List.take, List.map, List.reverse, List.reverseAux, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.append, List.nil_append, List.cons_append] using hraw

/-! ### Substitution equalities -/

private theorem subst_jTerm : Tm.subst jSigma jTerm = jIotaTerm := by
  simp [jTerm, jIotaTerm, jMotive, jSigma, refl, Tm.subst, Tm.upSubN, Tm.upSub,
    Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

private theorem subst_jResult : Tm.subst jSigma jResult = jIotaType := by
  simp [jResult, jIotaType, jSigma, refl, Tm.subst, Tm.shift, Tm.rename, Tm.upRen,
    Tm.shiftSub]

private theorem subst_ctxLookup_three :
    Tm.subst jSigma
        (Tm.pi (Tm.var 5)
          (Tm.pi (Tm.ind 0 [Tm.var 6, Tm.var 5, Tm.var 0]) (Tm.sort 0)))
      = Tm.pi (Tm.var 5)
          (Tm.pi (Tm.ind 0 [Tm.var 6, Tm.var 5, Tm.var 0]) (Tm.sort 0)) := by
  simp [jSigma, Tm.subst, Tm.upSub, Tm.shift, Tm.rename, Tm.upRen, Tm.shiftSub]

/-! ### The typed context morphism -/

private theorem jSigma_ctxMap : CtxMap [Eq_sig] jSigma ctxJ ctxJ := by
  intro x A hx
  match x with
  | 0 =>
      rw [ctxLookup_ctxJ_zero] at hx
      cases hx
      simpa [jSigma, refl, Tm.subst] using refl_five_four_hasType
  | 1 =>
      rw [ctxLookup_ctxJ_one] at hx
      cases hx
      simpa [jSigma, Tm.subst] using
        (HasType.var ctxJ 4 (.var 5) ctxLookup_ctxJ_four)
  | 2 =>
      rw [ctxLookup_ctxJ_two] at hx
      cases hx
      simpa [jSigma, Tm.subst] using
        (HasType.var ctxJ 2 _ ctxLookup_ctxJ_two)
  | 3 =>
      rw [ctxLookup_ctxJ_three] at hx
      cases hx
      rw [subst_ctxLookup_three]
      exact HasType.var ctxJ 3 _ ctxLookup_ctxJ_three
  | 4 =>
      rw [ctxLookup_ctxJ_four] at hx
      cases hx
      simpa [jSigma, Tm.subst] using
        (HasType.var ctxJ 4 (.var 5) ctxLookup_ctxJ_four)
  | 5 =>
      rw [ctxLookup_ctxJ_five] at hx
      cases hx
      simpa [jSigma, Tm.subst] using
        (HasType.var ctxJ 5 (.sort 0) ctxLookup_ctxJ_five)
  | k + 6 =>
      have hnone : ctxLookup ctxJ (k + 6) = none := by
        rw [show k + 6 = 6 + k by omega]
        exact ctxLookup_ctxJ_six_add k
      rw [hnone] at hx
      cases hx

/-! ### The instantiated J term and its reduct -/

/-- The substituted J term is typed at the substituted J result. -/
private theorem jIota_case_hasType :
    HasType [Eq_sig] ctxJ jIotaTerm jIotaType := by
  have hsub := hasType_subst_general (env := [Eq_sig]) (Γ := ctxJ) (Δ := ctxJ)
    (σ := jSigma) wellFormedEnv_Eq envIndexArity_Eq envBranchOrdered_Eq
    jSigma_ctxMap J_has_type_proof
  rwa [subst_jTerm, subst_jResult] at hsub

/-- The J/`refl` instance and its iota reduct, the `d` branch `var 2`, are
well typed at the same type. -/
theorem jIota_preserves_hasType :
    HasType [Eq_sig] ctxJ jIotaTerm jIotaType ∧
      HasType [Eq_sig] ctxJ (.var 2) jIotaType := by
  have hbr : Tm.branch [Tm.var 2] 0 = some (Tm.var 2) := by
    simp [Tm.branch]
  exact ⟨jIota_case_hasType,
    caseIota_preserves_hasType (brs := [Tm.var 2]) (br := Tm.var 2)
      lookupIndStrict_Eq_sig_zero lookupCtor_Eq_sig_zero rfl rfl hbr
      jIota_case_hasType⟩

end Transport.Mltt
