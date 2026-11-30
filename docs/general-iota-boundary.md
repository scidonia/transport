# General constructor iota boundary

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

Nullary case-iota is proved.  The general rule

```text
case I n (roll I c args) C brs
  ->  applyMany br (args.drop sig.params.length)
```

is not a local extension of `StepConv` yet, for two independent reasons.

## Signature-indexed step

`StepConv` carries no `env`, `IndSig`, or data-parameter count.  The drop index
`sig.params.length` is not recoverable from `Tm.case I n ...`: `n` is the
number of family indices, not the number of data parameters.  A general iota
rule needs a signature-indexed step relation

```text
StepDep env : Tm -> Tm -> Prop
```

with `lookupIndStrict env I = some sig`, `lookupCtor sig c = some ctor`, and the
full argument-length condition.

## Branch application judgement

`branchApply_hasType` types `applyMany br args` only when

```text
HasType env Γ br (branchPi ...)
```

holds.  `HasTypeDep.caseDep` gives the branch at `branchPi` in `HasTypeDep`,
and `HasType.case` now gives the same branch shape in the old judgment.
`HasTypeDep` now carries its own `lam` and `app` rules and does not embed
`HasType`; `branchApplyDep_hasType` types `applyMany` over it, so the
old-judgment `branchApply_hasType` is no longer the only ingredient.  See
`docs/formalization.md` for the current boundary.

## Next order

1. Add/choose the `HasTypeDep` function application judgement.  Done: `app`
   and `lam` are `HasTypeDep` constructors.
2. Prove `branchApply_HasTypeDep`.  Done: `branchApplyDep_hasType`.
3. Define `StepDep env` with the general iota rule.  Done:
   `Transport/Mltt/StepDep.lean`.
4. Prove subject reduction up to conversion for that rule.

Adding the iota rule to `StepConv` now would be untypable and misleading.

## Full-convention restriction

A same-type iota theorem over an arbitrary `HasTypeDep` derivation is not
immediate: the old `HasType` and the dependent rules coexist as separate
relations, and the dependent core has its own `var`/`sort`/`pi`/`lam`/`app`
rules.  `HasType.roll` and `rollDep` now share the full-argument result-index
convention, so a roll is typed consistently across both.  The two relations
also share the `case` branch shape now: both type the branch at the
`Π`-telescope `branchPi`.  `HasTypeDepFun` has no conversion rule identifying
an old-judgment typing with a `HasTypeDepFun` derivation, so iota over the
union judgment is still not stated.

The corrected target is the full-argument convention only:

```text
HasTypeDepFun env Γ br (branchPi …)
+ constructor-argument typings
+ the rollDep scrutinee typing
--------------------------------
HasTypeDepFun env Γ (applyMany br (args.drop P))
  (substMany args.reverse (branchTy …))
```

with `StepDep env` carrying the family signature and the full argument-length
condition.  The general rule must not be stated over the union judgment.
