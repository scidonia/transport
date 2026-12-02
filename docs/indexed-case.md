# Index-changing case scrutiny

`Transport.Mltt.CaseScrutIndexed` types a dependent elimination whose
scrutinee is rewritten to a **different instance of the same family**: the
rewritten scrutinee is typed at the index list `args'` while the elimination
keeps describing its source instance `args`.  The same-instance statement
`Transport.Mltt.Dependent.caseScrut_hasTypeConv`, whose rewritten scrutinee is
typed at `args` itself, remains in `Transport.Mltt.CaseScrutTyped` and is not
replaced.

The transport between the two instances is an explicit typed index conversion
`TypedConv env Γ k (.ind I args') (.ind I args)`.  The untyped conversion of
the instance therefore enters the statement only as the third component of a
typed premise, never as the premise itself.

## The statement

```lean
theorem caseScrutIndexed_hasTypeConv
    {env : Env} {Γ : Ctx} {I n : Nat} {sig : IndSig} {s s' C : Tm}
    {brs : List Tm} {i : Nat} {args args' : List Tm} {k : Nat}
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
    (hs' : HasType env Γ s' (.ind I args'))
    (hindex : TypedConv env Γ k (.ind I args') (.ind I args))
    (hstep : StepDepCtx env s s') :
    HasTypeDepConv env Γ (.case I n s' C brs)
      (substMany ([s] ++ (args.drop sig.params.length).reverse) C)
```

## The premises

`hlook`, `hn`, `hlen`, `hmotive`, `hbrs` and `hbranch` are exactly the
non-scrutinee premises of `HasType.case` in `Transport/Mltt/Core.lean`, read at
the source index list `args`.  The source scrutinee typing
`HasType env Γ s (.ind I args)` is not among them: the reduct is typed at `s'`,
so that typing is not needed.  The same-instance statement has the same shape,
for the same reason.

The three premises that carry the index change are:

- `hs' : HasType env Γ s' (.ind I args')` types the rewritten scrutinee at its
  own instance `args'`;
- `hindex : TypedConv env Γ k (.ind I args') (.ind I args)` is the typed index
  conversion between the two instances;
- `hstep : StepDepCtx env s s'` is the contextual step that rewrites the
  scrutinee.

The conclusion is a conversion-aware typing of the case term at the **source**
elimination's result type
`substMany ([s] ++ (args.drop sig.params.length).reverse) C`, not at the
instance of the rewritten scrutinee.  The case term itself is unchanged: only
its type is transported.

## Why the premise is typed

`TypedConv env Γ k A B` is defined in `Transport/Mltt/TypedConv.lean` as the
conjunction

```lean
HasType env Γ A (.sort k) ∧ HasType env Γ B (.sort k) ∧ StepDepConv env A B
```

so a typed index conversion supplies both family instances at a common sort
and the untyped conversion between them.  The proof reads the conversion
through the projection `TypedConv.toConv`, which returns only the
`StepDepConv env (.ind I args') (.ind I args)` component; neither typing
component is used to discharge a goal.  Their role is to make the conversion
premise typed at the statement, and they are what a caller of the theorem has
to supply.  A bare `StepDepConv` between the instances would not state the
same result.

## The proof

`HasTypeDepConv.case` is applied at the rewritten scrutinee `s'` and the
source index list `args`, with the scrutinee premise
`.conv (.ofHasType hs') hindex.toConv`, so the rule's conversion-aware
scrutinee typing is built from the typed conversion rather than assumed.  The
rule concludes at `substMany ([s'] ++ rest) C`, the motive instance for the
rewritten scrutinee.  `substMany_cons_conv hstep.toConv` relates that instance
to `substMany ([s] ++ rest) C`, and one more `HasTypeDepConv.conv` transports
the typing along that conversion, leaving the case term fixed.

## What is not claimed

- The reduct is **not** typed at its own instance `args'`; only the source
  result type is.
- No iota or `J` soundness is claimed.
- `StepDepTyped.caseScrut` in `Transport/Mltt/StepDepTypedRel.lean` still
  requires the rewritten scrutinee's typing at the source instance
  `.ind I args`; no constructor was added to that relation, and index-changing
  case typing is stated for `HasTypeDepConv` rather than for the derivational
  typed step.
- The index count is fixed.  Both `HasType.ind` and `StepDepConvList` fix the
  argument-list length, so the statement covers a change of index *terms* at a
  fixed family arity, not a change of arity.

## Non-vacuity

The instance is a two-index family with no parameters and one nullary
constructor, whose index types are `.sort 1`:

```lean
def Idx2_sig : IndSig where
  params := []
  indices := [.sort 1, .sort 1]
  level := 0
  ctors := [
    { paramTys := [], recArgs := [], indices := [.sort 1, .sort 1] }
  ]

def idx2Args' : List Tm :=
  [.app (.lam (.sort 1) (.sort 0)) (.sort 0), .sort 0]

def idx2Args : List Tm := [.sort 0, .sort 0]
```

The head index term of `idx2Args'` is a β-redex typed at `.sort 1` that steps
to `.sort 0`, the head term of `idx2Args`.  The two lists differ, and the
difference is part of the theorem:

```lean
theorem caseScrutIndexed_witness :
    idx2Args' ≠ idx2Args ∧
    HasTypeDepConv [Idx2_sig] [.ind 0 idx2Args']
      (.case 0 2 (.var 0) (.sort 1) [.sort 0]) (.sort 1)
```

The second conjunct instantiates every premise of the indexed statement:
environment `[Idx2_sig]`, context `[.ind 0 idx2Args']`, `n = 2`, motive
`.sort 1` at `.sort 2`, a single branch `.sort 0` checked at `.sort 1`, the
rewritten scrutinee `.var 0` typed at `args'`, the typed index conversion
`TypedConv [Idx2_sig] [.ind 0 idx2Args'] 1 (.ind 0 idx2Args') (.ind 0 idx2Args)`
built from the pointwise conversion, and the β-step
`app (lam (sort 0) (var 0)) (var 0) → var 0`.  The first conjunct is proved,
so the instance is not a relabelled same-instance one.

## Trust

Observed `#print axioms` output:

```text
'Transport.Mltt.Dependent.caseScrutIndexed_hasTypeConv' depends on axioms: [propext, Quot.sound]
'Transport.Mltt.Dependent.caseScrutIndexed_witness' depends on axioms: [propext, Quot.sound]
```

The same-instance `Transport.Mltt.Dependent.caseScrut_hasTypeConv` reports
`[propext, Quot.sound]` as well.  The module contains no `sorry`, no `admit`,
no `native_decide`, and no new `axiom`; both theorems are kernel-checked by
`nix develop -c lake build` together with the rest of the development.  The
footprint is the one recorded in [formalization.md](formalization.md); no
`Classical.choice` appears.

## Roadmap

This page describes the `C3` item of [ROADMAP.md](../ROADMAP.md).
