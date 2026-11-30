import Transport.Mltt.Conventions
import Transport.Mltt.Dependent

/-!
# The dependent `Vec` constructor `cons`

`VecDep_sig.ctors[1]` is the `cons` constructor, whose full argument list is
`[A, n, a, v]` with `v : Vec A n` and whose result index is `suc n`.  The term
`.roll 1 1 [A, n, a, v]` is typed through `HasTypeDep.rollDep`, the first
non-nullary instance of the full-argument roll rule.
-/

namespace Transport.Mltt.Conventions

open Transport.Mltt
open Transport.Mltt.Dependent

/-- `cons` at `[A, n, a, v]` is a `Vec A (suc n)`. -/
theorem vecDep_cons_hasType :
    HasTypeDep [NatDep_sig, VecDep_sig]
      [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0]
      (.roll 1 1 [.var 3, .var 2, .var 1, .var 0])
      (.ind 1 [.var 3, .roll 0 1 [.var 2]]) := by
  have h3 :
      ctxLookup [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0] 3
        = some (.sort 0) := by
    simp [ctxLookup, Tm.shift, Tm.rename]
  have h2 :
      ctxLookup [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0] 2
        = some (.ind 0 []) := by
    simp [ctxLookup, Tm.shift, Tm.rename]
  have h1 :
      ctxLookup [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0] 1
        = some (.var 3) := by
    simp [ctxLookup, Tm.shift, Tm.rename, Tm.shiftSub]
  have h0 :
      ctxLookup [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0] 0
        = some (.ind 1 [.var 3, .var 2]) := by
    simp [ctxLookup, Tm.shift, Tm.rename, Tm.shiftSub]
  have hctor : lookupCtor VecDep_sig 1 = some (VecDep_sig.ctors[1]) := by
    simp [lookupCtor, lookup, VecDep_sig]
  have hlen : ([.var 3, .var 2, .var 1, .var 0] : List Tm).length
      = VecDep_sig.params.length + VecDep_sig.ctors[1].paramTys.length
        + VecDep_sig.ctors[1].recArgs.length := by
    simp [VecDep_sig]
  simpa [VecDep_sig, substMany, Tm.subst] using
    (HasTypeDep.rollDep
      [.ind 1 [.var 2, .var 1], .var 1, .ind 0 [], .sort 0]
      1 VecDep_sig 1 (VecDep_sig.ctors[1])
      [.var 3, .var 2, .var 1, .var 0] vecDep_gate hctor hlen
      (by
        intro i a A ha hA
        cases i with
        | zero =>
            simp [VecDep_sig, substMany, Tm.subst] at ha hA
            subst a
            subst A
            exact HasTypeDep.ofHasType (HasType.var _ 3 (.sort 0) h3)
        | succ i =>
            simp [VecDep_sig] at ha)
      (by
        intro i a A ha hA
        cases i with
        | zero =>
            simp [VecDep_sig, substMany, Tm.subst] at ha hA
            subst a
            subst A
            exact HasTypeDep.ofHasType (HasType.var _ 2 (.ind 0 []) h2)
        | succ i =>
            cases i with
            | zero =>
                simp [VecDep_sig, substMany, Tm.subst] at ha hA
                subst a
                subst A
                exact HasTypeDep.ofHasType (HasType.var _ 1 (.var 3) h1)
            | succ i =>
                simp [VecDep_sig] at ha)
      (by
        intro i r idxs hr hidx
        cases i with
        | zero =>
            simp [VecDep_sig] at hr hidx
            subst r
            subst idxs
            simpa [VecDep_sig, substMany, Tm.subst] using
              (HasTypeDep.ofHasType
                (HasType.var _ 0 (.ind 1 [.var 3, .var 2]) h0))
        | succ i =>
            simp [VecDep_sig] at hr))

end Transport.Mltt.Conventions
