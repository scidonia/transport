import Transport.Mltt.HasTypeDepConv

set_option linter.deprecated false

/-!
# Dependent iota subject reduction up to conversion

`Transport.Mltt.StepDep.stepDep_iota_hasType` types the iota reduct
`applyMany br (args.drop sig.params.length)` at the case's own result type in
the application-closed relation `HasTypeDepFun`.  `HasTypeDepFun` embeds
`HasTypeDep` and closes it under application of a typed argument, so the
second component of that theorem embeds into `HasTypeDep` and then into
`HasTypeDepConv`, the dependent typing judgment up to type conversion.

The translation `HasTypeDepFun.toDep` is a plain structural induction: the
`ofDep` case is the premise itself, and the `app` case applies
`HasTypeDep.app` to the translated function and the original argument typing.

`stepDep_iota_hasTypeConv` keeps every premise of `stepDep_iota_hasType`
explicit.  In particular the telescope-argument typing `hargs` remains a
hypothesis: it is the premise `branchApplyDep_hasType` carries, and it is not
derived from `caseDep`, which types branches only at `branchPi`.  Reduction
under an application argument or a `case` scrutinee is not covered here, and
this file adds neither a `StepDep` constructor nor a conversion congruence.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Subst
open Transport.Mltt.BranchApply

/-- `HasTypeDepFun` implies `HasTypeDep`: embedding a derivation is the
identity, and application translates by `HasTypeDep.app`. -/
theorem HasTypeDepFun.toDep {env : Env} {Γ : Ctx} {t A : Tm} :
    HasTypeDepFun env Γ t A → HasTypeDep env Γ t A := by
  intro h
  induction h with
  | ofDep h => exact h
  | app hf hu ih => exact HasTypeDep.app _ _ _ _ _ ih hu

/-- The iota reduct of a dependent case is typed up to conversion at the
case's own result type, in the full-argument (`rollDep`) convention.  Every
premise of `stepDep_iota_hasType` is kept, including the telescope-argument
typing `hargs`, which is not derivable from `caseDep`.  Contextual reduction
(typing under an application argument or a case scrutinee) is not covered. -/
theorem stepDep_iota_hasTypeConv
    {env : Env} {Γ : Ctx} {I n c : Nat} {sig : IndSig} {ctor : CtorSig}
    {args : List Tm} {C : Tm} {brs : List Tm} {br : Tm} {i : Nat}
    (hlook : lookupIndStrict env I = some sig)
    (hctor : lookupCtor sig c = some ctor)
    (hlen : args.length =
      sig.params.length + ctor.paramTys.length + ctor.recArgs.length)
    (hbr : Tm.branch brs c = some br)
    (hn : n = sig.indices.length)
    (harity : ctor.indices.length = sig.indices.length)
    (hroll : HasTypeDep env Γ (.roll I c args)
      (.ind I (args.take sig.params.length ++ ctor.indices.map (substMany args))))
    (hmotive : HasTypeDep env
      (caseMotiveCtx Γ I sig (args.take sig.params.length)) C (.sort i))
    (hbrs : brs.length = sig.ctors.length)
    (hbranch : ∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
      lookupCtor sig c' = some ctor' →
      Tm.branch brs c' = some br' →
      HasTypeDep env Γ br'
        (branchPi I c' ctor' (args.take sig.params.length) C))
    (hidx : ∀ d ∈ ctor.indices,
      WellScoped (sig.params.length + ctor.paramTys.length + ctor.recArgs.length) d)
    (hargs : ∀ (k : Nat) (a A : Tm),
      (args.drop sig.params.length)[k]? = some a →
      (branchTys I ctor (args.take sig.params.length))[k]? = some A →
      HasTypeDep env Γ a
        (substMany ((args.drop sig.params.length).take k).reverse A)) :
    HasTypeDepConv env Γ (applyMany br (args.drop sig.params.length))
      (substMany ([.roll I c args] ++
        (ctor.indices.map (substMany args)).reverse) C) :=
  HasTypeDepConv.ofHasTypeDep
    (HasTypeDepFun.toDep
      (stepDep_iota_hasType hlook hctor hlen hbr hn harity hroll hmotive
        hbrs hbranch hidx hargs).2)

end Transport.Mltt.Dependent
