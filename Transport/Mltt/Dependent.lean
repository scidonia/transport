import Transport.Mltt.Core

/-!
# Dependent elimination for indexed families

The core `HasType.case` types each branch at the Π-telescope
`branchPi I c ctor params C` over the constructor's argument telescope, read at
the depths of its own binders.  The dependent `case` rule is that same rule and
the dependent `roll` rule is `HasType.roll`, so the Eq weakening and beta
proofs run over the single core judgment.

The branch is a Π-telescope over the constructor's argument telescope
`Δ_i = (ctor.paramTys, ctor.recArgs)`, instantiated at the data parameters,
and the branch value is the matching λ-telescope.  The telescope definitions
(`branchPi`, `branchTys`, `branchTy`, `branchLam`) live in
`Transport.Mltt.Core`, before the judgment, so the case rule and the examples
below share them.  The branch result is the motive at the constructor's result
indices and the `roll` term, the non-recursive case branch
`Π Δ_i. P u_i (c_i Δ_i)`.

Renaming is proved in `Transport.Mltt.HasTypeDepRename`, under the
telescope-ordering invariant `EnvBranchOrdered` that the depth-aware reading
needs.  Substitution is in `Transport.Mltt.HasTypeDepSubst`, over a typed
context morphism whose images are typed by the same judgment.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-! ## A dependent case with a constructor parameter

`Unit_sig` has one constructor `c (A : sort 1) : Unit`.  The case below
eliminates it at the constant motive `sort 1`; the branch is
`λ (A : sort 1). sort 0`, a telescope abstraction over the constructor
argument, typed at `Π (A : sort 1). sort 1`.
-/

def Unit_sig : IndSig where
  params := []
  indices := []
  level := 0
  ctors := [
    { paramTys := [.sort 1], recArgs := [], indices := [] }
  ]

def unitVal : Tm := .roll 0 0 [.sort 0]

/-- `unitVal` under the dependent `roll` rule. -/
theorem unitVal_hasTypeDep : HasType [Unit_sig] [] unitVal (.ind 0 []) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, occursIndFuel, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  refine HasType.roll [] 0 Unit_sig 0 (Unit_sig.ctors[0]) [.sort 0]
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
        exact HasType.sort [] 0
    | succ i =>
        simp [Unit_sig] at ha
  · intro i r idxs _ hidx
    simp [Unit_sig] at hidx

theorem unit_caseDep :
    HasType [Unit_sig] []
      (.case 0 0 unitVal (.sort 1)
        [branchLam 0 (Unit_sig.ctors[0]) [] (.sort 0)]) (.sort 1) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, occursIndFuel, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  simpa [substMany, Tm.subst, Unit_sig] using
    (HasType.case [] 0 0 Unit_sig unitVal (.sort 1)
      [branchLam 0 (Unit_sig.ctors[0]) [] (.sort 0)] 2 []
      hlook rfl rfl
      unitVal_hasTypeDep
      (HasType.sort (env := [Unit_sig])
        (caseMotiveCtx [] 0 Unit_sig
          (List.take Unit_sig.params.length ([] : List Tm))) 1)
      rfl
      (by
        intro c ctor br hctor hbr
        cases c with
        | zero =>
            simp [Unit_sig, lookupCtor, lookup] at hctor
            subst hctor
            simp [Tm.branch] at hbr
            subst hbr
            simpa [branchLam, branchLamAux, branchPi, branchPiAux, branchRawTys,
              branchTys, branchTysAux, branchTy, branchVars, branchEntry,
              branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
              Tm.shiftSub, Unit_sig]
              using (HasType.lam (env := [Unit_sig]) [] (.sort 1) (.sort 0) (.sort 1) 2
                (HasType.sort [] 1)
                (HasType.sort [.sort 1] 0))
        | succ c =>
            simp [Unit_sig, lookupCtor, lookup] at hctor))

end Transport.Mltt.Dependent
