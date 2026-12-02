import Transport.Mltt.StepDepTypedRel
import Transport.Mltt.HasTypeDepConv
import Transport.Mltt.StepDepIotaConv
import Transport.Mltt.CaseScrutTyped

set_option linter.deprecated false

/-!
# Subject reduction for the derivational typed step

A step of `StepDepTyped env Γ A t t'` is derivational: each constructor
records the typed-context premises it needs, but none records the typing of
the whole step's target.  `subject_reduction` therefore derives the target
typing from the source typing `HasTypeDepConv env Γ t A`, under the
environment predicates, one constructor case at a time.

The closed instances `witness_beta`, `witness_iota`, `witness_appFun`,
`witness_appArg`, `witness_caseScrut` and `witness_subjectReduction` inhabit
the premise sets of the constructors and of `subject_reduction`;
`unitRollCtx` supplies the one-entry-context scrutinee typing that the
`caseScrut` instance needs.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Subst
open Transport.Mltt.BranchApply

namespace StepDepTyped

theorem subject_reduction
    {env : Env} {Γ : Ctx} {A t t' : Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (h : StepDepTyped env Γ A t t')
    (ht : HasTypeDepConv env Γ t A) :
    HasTypeDepConv env Γ t' A := by
  induction h with
  | beta => exact betaDepConv_preserves_hasType hEnv hFull hArity hOrder ht
  | iota hlook hctor hlen hbr hn harity hroll hmotive hbrs hbranch hidx hargs =>
      exact stepDep_iota_hasTypeConv hlook hctor hlen hbr hn harity hroll
        hmotive hbrs hbranch hidx hargs
  | appFun hf hftgt hu hsub ih =>
      exact .ofHasType (HasType.app _ _ _ _ _ hftgt hu)
  | appArg hf hu' hsub ih =>
      exact .conv (.ofHasType (HasType.app _ _ _ _ _ hf hu'))
        (StepDepConv.symm (StepDepConv.subst0 hsub.toConv))
  | caseScrut hlook hn hlen hs' hmotive hbrs hbranch hsub ih =>
      exact caseScrut_hasTypeConv hlook hn hlen hmotive hbrs hbranch hs'
        hsub.erase

private theorem unitRollCtx : HasType [Unit_sig] [.sort 0] (.roll 0 0 [.sort 0]) (.ind 0 []) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  refine HasType.roll [.sort 0] 0 Unit_sig 0 (Unit_sig.ctors[0]) [.sort 0]
    hlook ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · intro i a A ha _
    simp [Unit_sig] at ha
  · intro i a A ha hA
    cases i with
    | zero =>
        simp [Unit_sig, substMany, Tm.subst] at ha hA
        subst a
        subst A
        exact HasType.sort [.sort 0] 0
    | succ i => simp [Unit_sig] at ha
  · intro i r idxs _ hidx
    simp [Unit_sig] at hidx

theorem witness_beta : StepDepTyped ([] : Env) [] (.sort 0)
    (.app (.lam (.sort 0) (.sort 0)) (.sort 0)) (.sort 0) := by
  simpa [Tm.subst0, Tm.subst] using
    (StepDepTyped.beta (env := ([] : Env)) (Γ := [])
      (A := .sort 0) (t := .sort 0) (u := .sort 0) (B := .sort 0))

theorem witness_iota : StepDepTyped [Unit_sig] [] (.sort 1)
    (.case 0 0 (.roll 0 0 [.sort 0]) (.sort 1) unitIotaBrs)
    (applyMany (.lam (.sort 1) (.sort 0)) [.sort 0]) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  have hctor : lookupCtor Unit_sig 0 = some (Unit_sig.ctors[0]) := by
    simp [lookupCtor, lookup, Unit_sig]
  have hbr : Tm.branch unitIotaBrs 0 = some (.lam (.sort 1) (.sort 0)) := by
    simp [unitIotaBrs, Tm.branch]
  have htake0 : (([.sort 0] : List Tm).take Unit_sig.params.length) = [] := by
    simp [Unit_sig]
  have hargs : ∀ (k : Nat) (a A : Tm),
      (List.drop Unit_sig.params.length [.sort 0])[k]? = some a →
      (branchTys 0 (Unit_sig.ctors[0])
        (([.sort 0] : List Tm).take Unit_sig.params.length))[k]? = some A →
      HasType [Unit_sig] [] a
        (substMany (List.take k
          (List.drop Unit_sig.params.length [.sort 0])).reverse A) := by
    intro k a A ha hA
    cases k with
    | zero =>
        simp only [Unit_sig, List.length_nil, List.drop_zero,
          List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        rw [htake0, unitIota_branchTys] at hA
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        simpa [substMany, Tm.subst] using
          (HasType.sort (env := [Unit_sig]) (Γ := []) 0)
    | succ k =>
        simp only [Unit_sig, List.length_nil, List.drop_zero,
          List.getElem?_cons_succ] at ha
        simp at ha
  have hbranch : ∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
      lookupCtor Unit_sig c' = some ctor' →
      Tm.branch unitIotaBrs c' = some br' →
      HasType [Unit_sig] [] br'
        (branchPi 0 c' ctor' (([.sort 0] : List Tm).take Unit_sig.params.length)
          (.sort 1)) := by
    intro c' ctor' br' hc' hb'
    cases c' with
    | zero =>
        rw [hctor] at hc'
        injection hc' with hc'
        subst hc'
        rw [hbr] at hb'
        injection hb' with hb'
        subst hb'
        simpa [branchPi, branchPiAux, branchRawTys, branchTy, branchVars,
          branchEntry, branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
          Tm.shiftSub, List.take, Unit_sig] using
          (HasType.lam (env := [Unit_sig]) (Γ := []) (.sort 1) (.sort 0)
            (.sort 1) 2 (HasType.sort [] 1) (HasType.sort [.sort 1] 0))
    | succ c'' => simp [lookupCtor, lookup, Unit_sig] at hc'
  simpa [substMany, Tm.subst, applyMany, Unit_sig] using
    (StepDepTyped.iota (env := [Unit_sig]) (Γ := [])
      (I := 0) (n := 0) (c := 0) (sig := Unit_sig) (ctor := Unit_sig.ctors[0])
      (args := [.sort 0]) (C := .sort 1) (brs := unitIotaBrs)
      (br := .lam (.sort 1) (.sort 0)) (i := 2)
      hlook hctor (by simp [Unit_sig]) hbr rfl (by simp [Unit_sig])
      unitVal_hasTypeDep
      (by simpa [Unit_sig] using (HasType.sort (env := [Unit_sig])
        (Γ := caseMotiveCtx [] 0 Unit_sig ([] : List Tm)) 1))
      (by simp [unitIotaBrs, Unit_sig]) hbranch
      (by intro d hd; simp [Unit_sig] at hd) hargs)

theorem witness_appFun : StepDepTyped ([] : Env) [.sort 0] (.sort 0)
    (.app (.app (.lam (.sort 0) (.lam (.sort 0) (.var 0))) (.var 0)) (.var 0))
    (.app (.lam (.sort 0) (.var 0)) (.var 0)) := by
  have hu : HasType ([] : Env) [.sort 0] (.var 0) (.sort 0) :=
    HasType.var _ 0 (.sort 0) (by simp [ctxLookup, Tm.shift, Tm.rename])
  have hinner : HasType ([] : Env) [.sort 0]
      (.lam (.sort 0) (.var 0)) (.pi (.sort 0) (.sort 0)) :=
    HasType.lam [.sort 0] (.sort 0) (.var 0) (.sort 0) 1
      (HasType.sort _ 0)
      (HasType.var _ 0 (.sort 0)
        (by simp [ctxExtend, ctxLookup, Tm.shift, Tm.rename]))
  have hinner2 : HasType ([] : Env) [.sort 0, .sort 0]
      (.lam (.sort 0) (.var 0)) (.pi (.sort 0) (.sort 0)) :=
    HasType.lam [.sort 0, .sort 0] (.sort 0) (.var 0) (.sort 0) 1
      (HasType.sort _ 0)
      (HasType.var _ 0 (.sort 0)
        (by simp [ctxExtend, ctxLookup, Tm.shift, Tm.rename]))
  have houter : HasType ([] : Env) [.sort 0]
      (.lam (.sort 0) (.lam (.sort 0) (.var 0)))
      (.pi (.sort 0) (.pi (.sort 0) (.sort 0))) :=
    HasType.lam [.sort 0] (.sort 0) (.lam (.sort 0) (.var 0))
      (.pi (.sort 0) (.sort 0)) 1 (HasType.sort _ 0) hinner2
  have hf : HasType ([] : Env) [.sort 0]
      (.app (.lam (.sort 0) (.lam (.sort 0) (.var 0))) (.var 0))
      (.pi (.sort 0) (.sort 0)) := by
    simpa [Tm.subst0, Tm.subst] using
      (HasType.app [.sort 0]
        (.lam (.sort 0) (.lam (.sort 0) (.var 0))) (.var 0)
        (.sort 0) (.pi (.sort 0) (.sort 0)) houter hu)
  have hsub : StepDepTyped ([] : Env) [.sort 0] (.pi (.sort 0) (.sort 0))
      (.app (.lam (.sort 0) (.lam (.sort 0) (.var 0))) (.var 0))
      (.lam (.sort 0) (.var 0)) := by
    simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
      (StepDepTyped.beta (env := ([] : Env)) (Γ := [.sort 0])
        (A := .sort 0) (t := .lam (.sort 0) (.var 0)) (u := .var 0)
        (B := .pi (.sort 0) (.sort 0)))
  simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
    (StepDepTyped.appFun (env := ([] : Env)) (Γ := [.sort 0])
      (f := .app (.lam (.sort 0) (.lam (.sort 0) (.var 0))) (.var 0))
      (f' := .lam (.sort 0) (.var 0)) (u := .var 0)
      (A := .sort 0) (B := .sort 0) hf hinner hu hsub)

theorem witness_appArg : StepDepTyped ([] : Env) [.sort 0] (.sort 0)
    (.app (.lam (.sort 0) (.var 0))
      (.app (.lam (.sort 0) (.var 0)) (.var 0)))
    (.app (.lam (.sort 0) (.var 0)) (.var 0)) := by
  have hf : HasType ([] : Env) [.sort 0]
      (.lam (.sort 0) (.var 0)) (.pi (.sort 0) (.sort 0)) :=
    HasType.lam [.sort 0] (.sort 0) (.var 0) (.sort 0) 1 (HasType.sort _ 0)
      (HasType.var _ 0 (.sort 0) (by simp [ctxExtend, ctxLookup, Tm.shift, Tm.rename]))
  have hu' : HasType ([] : Env) [.sort 0] (.var 0) (.sort 0) :=
    HasType.var _ 0 (.sort 0) (by simp [ctxLookup, Tm.shift, Tm.rename])
  have hsub : StepDepTyped ([] : Env) [.sort 0] (.sort 0)
      (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.var 0) := by
    simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
      (StepDepTyped.beta (env := ([] : Env)) (Γ := [.sort 0])
        (A := .sort 0) (t := .var 0) (u := .var 0) (B := .sort 0))
  simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
    (StepDepTyped.appArg (env := ([] : Env)) (Γ := [.sort 0])
      (f := .lam (.sort 0) (.var 0))
      (u := .app (.lam (.sort 0) (.var 0)) (.var 0)) (u' := .var 0)
      (A := .sort 0) (B := .sort 0) hf hu' hsub)

theorem witness_caseScrut : StepDepTyped [Unit_sig] [.sort 0] (.sort 1)
    (.case 0 0 (.app (.lam (.sort 0) (.roll 0 0 [.sort 0])) (.var 0))
      (.sort 1) unitIotaBrs)
    (.case 0 0 (.roll 0 0 [.sort 0]) (.sort 1) unitIotaBrs) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  have hctor : lookupCtor Unit_sig 0 = some (Unit_sig.ctors[0]) := by
    simp [lookupCtor, lookup, Unit_sig]
  have hbr : Tm.branch unitIotaBrs 0 = some (.lam (.sort 1) (.sort 0)) := by
    simp [unitIotaBrs, Tm.branch]
  have hbranch : ∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
      lookupCtor Unit_sig c' = some ctor' →
      Tm.branch unitIotaBrs c' = some br' →
      HasType [Unit_sig] [.sort 0] br'
        (branchPi 0 c' ctor' ([] : List Tm) (.sort 1)) := by
    intro c' ctor' br' hc' hb'
    cases c' with
    | zero =>
        rw [hctor] at hc'
        injection hc' with hc'
        subst hc'
        rw [hbr] at hb'
        injection hb' with hb'
        subst hb'
        simpa [branchPi, branchPiAux, branchRawTys, branchTy, branchVars,
          branchEntry, branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
          Tm.shiftSub, List.take, Unit_sig] using
          (HasType.lam (env := [Unit_sig]) (Γ := [.sort 0]) (.sort 1) (.sort 0)
            (.sort 1) 2 (HasType.sort [.sort 0] 1) (HasType.sort [.sort 1, .sort 0] 0))
    | succ c'' => simp [lookupCtor, lookup, Unit_sig] at hc'
  have hsub : StepDepTyped [Unit_sig] [.sort 0] (.ind 0 [])
      (.app (.lam (.sort 0) (.roll 0 0 [.sort 0])) (.var 0))
      (.roll 0 0 [.sort 0]) := by
    simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
      (StepDepTyped.beta (env := [Unit_sig]) (Γ := [.sort 0])
        (A := .sort 0) (t := .roll 0 0 [.sort 0]) (u := .var 0)
        (B := .ind 0 []))
  simpa [substMany, Tm.subst, Tm.shift, Tm.rename, Tm.shiftSub, List.take,
    List.drop, Unit_sig] using
    (StepDepTyped.caseScrut (env := [Unit_sig]) (Γ := [.sort 0])
      (I := 0) (n := 0) (sig := Unit_sig)
      (s := .app (.lam (.sort 0) (.roll 0 0 [.sort 0])) (.var 0))
      (s' := .roll 0 0 [.sort 0]) (C := .sort 1) (brs := unitIotaBrs)
      (i := 2) (args := [])
      hlook rfl rfl unitRollCtx
      (by simpa [Unit_sig] using (HasType.sort (env := [Unit_sig])
        (Γ := caseMotiveCtx [.sort 0] 0 Unit_sig ([] : List Tm)) 1))
      (by simp [unitIotaBrs, Unit_sig]) hbranch hsub)

theorem witness_subjectReduction :
    StepDepTyped ([] : Env) [.sort 0] (.sort 0)
      (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.var 0) ∧
    HasTypeDepConv ([] : Env) [.sort 0]
      (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.sort 0) ∧
    HasTypeDepConv ([] : Env) [.sort 0] (.var 0) (.sort 0) := by
  have h : StepDepTyped ([] : Env) [.sort 0] (.sort 0)
      (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.var 0) := by
    simpa [Tm.subst0, Tm.subst, Tm.upSub, Tm.shift, Tm.rename] using
      (StepDepTyped.beta (env := ([] : Env)) (Γ := [.sort 0])
        (A := .sort 0) (t := .var 0) (u := .var 0) (B := .sort 0))
  have hvar : HasType ([] : Env) [.sort 0] (.var 0) (.sort 0) :=
    HasType.var _ 0 (.sort 0) (by simp [ctxLookup, Tm.shift, Tm.rename])
  have hlam : HasType ([] : Env) [.sort 0]
      (.lam (.sort 0) (.var 0)) (.pi (.sort 0) (.sort 0)) :=
    HasType.lam [.sort 0] (.sort 0) (.var 0) (.sort 0) 1 (HasType.sort _ 0)
      (HasType.var _ 0 (.sort 0)
        (by simp [ctxExtend, ctxLookup, Tm.shift, Tm.rename]))
  have ht : HasTypeDepConv ([] : Env) [.sort 0]
      (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.sort 0) := by
    refine .ofHasType ?_
    simpa [Tm.subst0, Tm.subst] using
      (HasType.app [.sort 0] (.lam (.sort 0) (.var 0)) (.var 0)
        (.sort 0) (.sort 0) hlam hvar)
  have hEnv : WellFormedEnv ([] : Env) := by
    intro I sig hlook; simp [lookupInd, lookup] at hlook
  have hFull : WellFormedEnvFull ([] : Env) := by
    intro I sig hlook; simp [lookupInd, lookup] at hlook
  have hArity : EnvIndexArity ([] : Env) := by
    intro I sig hlook; simp [lookupInd, lookup] at hlook
  have hOrder : EnvBranchOrdered ([] : Env) := by
    intro I sig hlook; simp [lookupInd, lookup] at hlook
  exact ⟨h, ht, subject_reduction hEnv hFull hArity hOrder h ht⟩

end StepDepTyped

end Transport.Mltt.Dependent
