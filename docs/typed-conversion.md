# Typed conversion

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

`Transport.Mltt.TypedConv` defines a typed refinement of the untyped
conversion `StepDepConv` and proves the typing-level soundness needed to bound
the conversion-aware application rule.  `Transport.Mltt.HasTypeDepConv`
locates that obstruction against the existing conversion-aware typing judgment.

## The judgment

```lean
def TypedConv (env : Env) (Γ : Ctx) (i : Nat) (A B : Tm) : Prop :=
  HasType env Γ A (.sort i) ∧ HasType env Γ B (.sort i) ∧ StepDepConv env A B
```

`TypedConv env Γ i A B` holds when `A` and `B` are both typed at `.sort i` and
the untyped conversion relates them.  It is a refinement of `StepDepConv`, not
a rival relation: `TypedConv.toConv` forgets the two typing components and
returns the `StepDepConv env A B` they accompany.

The relation is an equivalence on the types of a fixed sort:
`TypedConv.refl` builds the identity conversion from one typing,
`TypedConv.symm` swaps the two typings and applies `StepDepConv.symm`, and
`TypedConv.trans` keeps the first source typing, the second target typing, and
chains the two conversions through `StepDepConv.trans`.

`TypedConv.pi` is the scoped Π-formation closure:

```text
TypedConv env Γ i A A'
HasType env (ctxExtend Γ A) B (.sort j)
HasType env (ctxExtend Γ A') B' (.sort j)
StepDepConv env B B'
⊢ TypedConv env Γ (Nat.max i j) (Π A. B) (Π A'. B')
```

Both extended-context codomain typings are explicit hypotheses, one for each
domain; the conclusion is assembled by `HasType.pi` twice and `StepDepConv.pi`.
The general form, which would derive the second codomain typing from the first
along `StepDepConv env A A'`, is not available; [Why the general Π congruence
is blocked](#why-the-general-π-congruence-is-blocked) below.

## What survives of type-former soundness

Conversion is not rigid in this calculus.  The closure `StepDepConv` has a
`symm` constructor, and a β-step's target can itself be a sort or a Π, so a
type former can convert to a term with a different head.  Head-rigidity,
`sort i ~ t → t = sort i`, is **false** here, and
`stepDepConv_not_rigid` records the counterexample:

```lean
theorem stepDepConv_not_rigid {env : Env} :
  StepDepConv env (.sort 0) (.app (.lam (.sort 1) (.sort 0)) (.sort 1))
```

The β-step contracts the application on the right to `sort 0`, and
`StepDepConv.symm` turns that step into a conversion whose source is the sort.
The same phenomenon is what makes the new relation non-reflexive on distinct
terms: `typedConv_nonvacuous` relates `Π (sort 0). sort 0` and its β-redex
`.app (.lam (.sort 0) (.pi (.sort 0) (.sort 0))) (.var 0)` at sort `1` in the
context `[.sort 0]`, so `TypedConv` is neither vacuous nor a disguised
equality.

What does survive is the sort level.  `TypedConv.sortIdx` states that a
`TypedConv` at sort `i` whose source is `.sort k` forces `i = k + 1`, so the
sort level is determined even though the term is not:

```lean
theorem TypedConv.sortIdx {env : Env} {Γ : Ctx} {i k : Nat} {B : Tm}
    (h : TypedConv env Γ i (.sort k) B) : i = k + 1
```

It composes `hasType_sort_inv` (a sort is typed only at the next sort) with
injectivity of the `sort` constructor: the level of a converted sort is fixed
while its term syntax stays non-rigid.

## The application obstruction

The conversion-aware application rule would read

```text
HasTypeDepConv env Γ f (Π A. B)
HasTypeDepConv env Γ u A
⊢ HasTypeDepConv env Γ (f u) (B[u])
```

When the argument is related to the domain only by conversion, the rule is not
admissible.  The obstruction uses four terms
(`Transport/Mltt/HasTypeDepConv.lean`):

```lean
def obstructB   : Tm  := .app (.lam (.sort 1) (.sort 0)) (.sort 1)
def obstructCtx : Ctx := [obstructB]
def obstructF   : Tm  := .lam (.sort 0) (.pi (.var 0) (.sort 0))
def obstructPi  : Tm  := .pi (.var 0) (.sort 0)
```

`obstructB` is a closed β-redex that contracts to `sort 0`; `obstructCtx` is the
one-entry context that stores it; `obstructF` is a function whose body is
`obstructPi`; and `obstructPi` is the β-reduct of applying `obstructF` to the
newest variable.

Both premises of the rule are inhabited at that context:

- `obstruct_var_conv : HasTypeDepConv env obstructCtx (.var 0) (.sort 0)` is the
  argument premise: the variable's lookup yields `obstructB`, and
  `obstructB_conv` converts that stored type to `sort 0`.
- `obstructF_typed : HasTypeDepConv env obstructCtx obstructF (.pi (.sort 0) (.sort 1))`
  is the function premise: the λ rule types the body `Π (var 0). sort 0` at
  `sort 1` (`i = 0`, `j = 1`) and the domain `sort 0` at `sort 1`.

The conclusion, however, is false.  `obstructPi_untyped` states that
`obstructPi` has no conversion-aware typing at all in `obstructCtx`, and
`obstructApp_untyped` states the same for the application itself.  The engine
is `hasTypeDepConv_elim`: a conversion-aware typing is either a `HasType`
derivation up to conversion or a `case`-headed term.  The `case` disjunct is a
term mismatch, and in the first disjunct the Π rule's domain premise makes the
variable's lookup return a sort while the context stores the application
`obstructB`.  The redex is not merely untyped up to conversion; it is not a
type at all (`obstructB_untyped`), because the application rule it would need
requires its argument `sort 1` to be typed at the domain `sort 1`, which
`hasType_sort_inv` forbids.

Two refutations state the negative result:

- `convApp_rule_not_derivable` refutes the rule as a schema: at the obstruction
  instance both premises hold and the conclusion is `obstructApp_untyped`'s
  refuted typing.
- `convApp_rule_incompatible_with_beta` shows the rule cannot be added even
  alongside β-preservation as an assumed principle: the rule types the redex,
  `StepDep.beta` contracts it to `obstructPi`, and β-preservation transports
  the typing to a term `obstructPi_untyped` says has none.

The typed relation explains why the obstruction cannot simply be replayed with
`TypedConv`.  `obstructB_conv` gives the untyped conversion `obstructB ~ sort 0`,
but `obstructB_untyped` gives `obstructB` no typing at any sort, so
`obstructB_not_typedConv` refuses the corresponding `TypedConv`.  The failure
is attributable to the typing component, not to a missing conversion.

## No application constructor

`HasTypeDepConv` (`Transport/Mltt/HasTypeDepConv.lean`) has exactly three
constructors: `ofHasType`, `conv`, and `case`.  No `app` constructor was added,
and `conv`'s second premise remains the untyped `StepDepConv env A B`.  The two
refutations above are the evidence that such a constructor would be unsound,
stronger than the absence of a constructor in the source.

`TypedConv` does not replace `conv` here.  Restricting `conv`'s premise to
`TypedConv` would turn the conversion rule into a typed one — `TypedConv.toConv`
supplies the `StepDepConv` premise `conv` consumes, and `typedConv_transport`
transports a plain typing along a typed conversion — but it
would change a judgment consumed by modules outside this change.  The
restriction is the available future route; the present change defines and
validates the typed relation and bounds the obstruction against the existing
judgment without altering it.

## Why the general Π congruence is blocked

`TypedConv.pi` takes the codomain typing under the converted domain as a
hypothesis because deriving it would require transporting a typing across
`StepDepConv env A A'` in the context, i.e. general weakening along a converted
domain.  That is open: the `ind`, `roll`, and `case` rules compute types by
`substMany`, and the stored signature types carry no free-variable bound, so
the commutation between a renaming and `substMany` lacks the well-formedness
condition it needs.  `docs/formalization.md` states the obstruction under "The
fragment".  `TypedConv.pi`'s extra hypotheses are therefore the honest scoped
form, not an oversight: they name exactly the component that is not derivable
in the present calculus.
