# Derivational typed reduction

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

`Transport.Mltt.StepDepTypedRel` defines `StepDepTyped`, the derivational
view of a contextual dependent step.  `Transport.Mltt.StepDepTyped` proves
subject reduction for it from the source typing.  The relation is not a filter
over `StepDepCtx` with stored typings: no constructor records the typing of the
whole step's target, and the target typing is derived one constructor case at
a time.

## The relation

```lean
inductive StepDepTyped (env : Env) : Ctx → Tm → Tm → Tm → Prop
```

`StepDepTyped env Γ A t t'` is a contextual step `t → t'` carrying the type
index `A` at which the step is typed.  It has five constructors, and each
concludes its step at the type index `A`:

| constructor | step | type index |
| --- | --- | --- |
| `StepDepTyped.beta` | `app (lam A t) u → subst0 u t` | `Tm.subst0 u B` |
| `StepDepTyped.iota` | `case I n (roll I c args) C brs → applyMany br (args.drop sig.params.length)` | `substMany ([.roll I c args] ++ (ctor.indices.map (substMany args)).reverse) C` |
| `StepDepTyped.appFun` | `app f u → app f' u` | `Tm.subst0 u B` |
| `StepDepTyped.appArg` | `app f u → app f u'` | `Tm.subst0 u B` |
| `StepDepTyped.caseScrut` | `case I n s C brs → case I n s' C brs` | `substMany ([s] ++ (args.drop sig.params.length).reverse) C` |

There is one constructor per head rule (`beta`, `iota`) and one per contextual
position the untyped closure `StepDepCtx` allows (`appFun`, `appArg`,
`caseScrut`).  Erasing the type indices of a typed step returns that same
contextual step as a `StepDepCtx` derivation.

## Typed-context premises

Each constructor records the typings its step needs to stay well typed, and
nothing else:

- `beta` records no typing premise.  Its source typing is a hypothesis of
  `subject_reduction`, and its reduct is typed by
  `betaDepConv_preserves_hasType`.
- `iota` records `lookupIndStrict env I = some sig`,
  `lookupCtor sig c = some ctor`, the full-argument length, the branch lookup
  `Tm.branch brs c = some br`, `n = sig.indices.length`, the index arity
  `ctor.indices.length = sig.indices.length`, the roll typing
  `HasType env Γ (.roll I c args) (.ind I (args.take sig.params.length ++ ctor.indices.map (substMany args)))`,
  the motive typing
  `HasType env (caseMotiveCtx Γ I sig (args.take sig.params.length)) C (.sort i)`,
  the branch count `brs.length = sig.ctors.length`, the per-branch typing
  against `branchPi I c' ctor' (args.take sig.params.length) C`, the
  well-scopedness of the constructor indices, and the telescope-argument
  typings against `branchTys I ctor (args.take sig.params.length)`.  These are
  the premises of `stepDep_iota_hasTypeConv`.
- `appFun` records both function typings
  `HasType env Γ f (.pi A B)` and `HasType env Γ f' (.pi A B)`, the argument
  typing `HasType env Γ u A`, and the substep
  `StepDepTyped env Γ (.pi A B) f f'`.  The target function typing is a
  premise because it cannot be recovered from a conversion-aware function
  typing.
- `appArg` records `HasType env Γ f (.pi A B)`, the target-argument typing
  `HasType env Γ u' A`, and the substep `StepDepTyped env Γ A u u'`.
- `caseScrut` records `lookupIndStrict env I = some sig`,
  `n = sig.indices.length`, the argument length, the rewritten scrutinee
  typing `HasType env Γ s' (.ind I args)`, the motive typing, the branch
  count, the per-branch typing, and the substep
  `StepDepTyped env Γ (.ind I args) s s'`.  The rewritten scrutinee is typed at
  the same family instance `ind I args` as the original, and the reduct is
  typed at that instance's motive substitution.

## Subject reduction

`StepDepTyped.subject_reduction` takes the environment invariants
`WellFormedEnv`, `WellFormedEnvFull`, `EnvIndexArity`, and
`EnvBranchOrdered`, a typed step `h : StepDepTyped env Γ A t t'`, and the
source typing `ht : HasTypeDepConv env Γ t A`, and returns
`HasTypeDepConv env Γ t' A`.  Nothing in the relation stores `t'`'s typing;
it follows from the source typing together with the constructor's premises:

- `beta` is `betaDepConv_preserves_hasType` applied to the source typing;
- `iota` is `stepDep_iota_hasTypeConv` applied to the constructor's premises;
- `appFun` types `app f' u` with `HasType.app` from the recorded target
  function typing and argument typing;
- `appArg` types `app f u'` with `HasType.app` and transports the result type
  along `StepDepConv.symm (StepDepConv.subst0 hsub.toConv)`, the conversion
  congruence that substitutes a convertible argument into a fixed family;
- `caseScrut` is `caseScrut_hasTypeConv` applied to the constructor's
  premises, with the substep's erasure supplying its `StepDepCtx` premise.

## Erasure and conversion

`StepDepTyped.erase` recovers the underlying contextual step
`StepDepCtx env t t'` by structural recursion, and `StepDepTyped.toConv`
returns `StepDepConv env t t'` as `erase` followed by
`StepDepCtx.toConv`.  A typed step is therefore still a step of the untyped
closure, and its endpoints are convertible.

## Boundary

- The relation is a derivational view of the typed fragment, not a new typing
  rule: no conversion-aware application rule for `HasTypeDepConv` is added.
  The negative results stand — `convApp_rule_not_derivable` shows that a
  conversion-aware application rule is not derivable, and
  `convApp_rule_incompatible_with_beta` shows it contradicts
  β-preservation.
- Case scrutiny is typed only at the same family instance: `caseScrut` requires
  `HasType env Γ s' (.ind I args)` with the same `args` as the original
  scrutinee's step.  Index-changing case scrutiny is roadmap item C3, not a
  claim of this relation; `caseScrut_hasTypeConv` states the same restriction
  for the conversion-aware judgment.  See [ROADMAP.md](../ROADMAP.md).

## Trust

The two modules contain no `sorry`, no `admit`, no `native_decide`, and no
`axiom`.  `#print axioms` reports `[propext, Quot.sound]` for
`StepDepTyped.erase`, `StepDepTyped.toConv`, and each of `witness_beta`,
`witness_iota`, `witness_appFun`, `witness_appArg`, `witness_caseScrut`.

`StepDepTyped.subject_reduction` and `witness_subjectReduction` report
`[propext, Classical.choice, Quot.sound]`.  The `Classical.choice` component is
inherited: the beta case calls the pre-existing `betaDepConv_preserves_hasType`,
whose footprint already carries it.  The narrower `propext`/`Quot.sound`-only
footprint does not apply to subject reduction, and this page does not claim it.
