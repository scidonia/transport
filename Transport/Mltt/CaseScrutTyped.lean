import Transport.Mltt.HasTypeDepConv
import Transport.Mltt.CaseScrutIndexed

set_option linter.deprecated false

/-!
# Typing a case whose scrutinee takes a contextual step

A `case` typing is a dependent elimination: its result type instantiates the
motive at the scrutinee and the family indices.  A contextual step under the
scrutinee therefore changes those instances, and the step alone does not type
the reduct.

This file types the step when the rewritten scrutinee is typed at the same
family instance as the source elimination.  The statement is made against the
source rule's own premises rather than against the source derivation: the
`HasType.case` index-argument list is not an index of the judgment, so
the result type of a case derivation does not determine it, and the rewritten
scrutinee's typing has to be given at that list explicitly.  The premises are
those of `HasType.case`, with the scrutinee typing `hscrut` left out
because the reduct's typing uses `hs'` instead.

`HasTypeDepConv.case` produces the target at the motive instance for the
rewritten scrutinee, and `substMany_cons_conv` identifies that instance with
the source one up to the scrutinee conversion, so the typing is transported.

Incidentally, the source result type is
`substMany ([s] ++ (args.drop sig.params.length).reverse) C`, and the target
instance differs only at the scrutinee's position in that list.  Index-changing
case typing is in `Transport.Mltt.CaseScrutIndexed`: it is a typing statement
for `HasTypeDepConv`, not subject reduction for `StepDepTyped`, and no iota or
`J` soundness enters either file.
-/

namespace Transport.Mltt.Dependent

/-- A contextual scrutinee step whose rewritten scrutinee is typed at the same
family instance `.ind I args` as the source elimination is typed up to
conversion at the source result type.  The source elimination is described by
the `HasType.case` premises at `args`; its scrutinee typing is not needed
because the reduct is typed at `s'` instead. -/
theorem caseScrut_hasTypeConv
    {env : Env} {Γ : Ctx} {I n : Nat} {sig : IndSig} {s s' C : Tm}
    {brs : List Tm} {i : Nat} {args : List Tm}
    (hlook : lookupIndStrict env I = some sig)
    (hn : n = sig.indices.length)
    (hlen : args.length = sig.params.length + sig.indices.length)
    (hmotive : HasType env
      (caseMotiveCtx Γ I sig (args.take sig.params.length)) C (.sort i))
    (hbrs : brs.length = sig.ctors.length)
    (hbranch : ∀ (c : Nat) (ctor : CtorSig) (br : Tm),
      lookupCtor sig c = some ctor →
      Tm.branch brs c = some br →
      HasType env Γ br
        (branchPi I c ctor (args.take sig.params.length) C))
    (hs' : HasType env Γ s' (.ind I args))
    (hstep : StepDepCtx env s s') :
    HasTypeDepConv env Γ (.case I n s' C brs)
      (substMany ([s] ++ (args.drop sig.params.length).reverse) C) := by
  refine HasTypeDepConv.conv
    (HasTypeDepConv.case Γ I n sig s' C brs i args hlook hn hlen
      (.ofHasType hs')
      (.ofHasType hmotive)
      hbrs
      (fun c ctor br hctor hbr => .ofHasType (hbranch c ctor br hctor hbr)))
    ?_
  exact substMany_cons_conv hstep.toConv

end Transport.Mltt.Dependent
