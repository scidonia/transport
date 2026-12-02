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

holds.  `HasType.case` types the branch at `branchPi`.  The legacy
`HasTypeDepFun` adds application closure over `HasType`, and
`branchApplyDep_hasType` types `applyMany` over it, so `branchApply_hasType`
is not the only ingredient.  See `docs/formalization.md` for the current
boundary.

## Next order

1. Add the function application closure.  Done: `HasTypeDepFun.ofDep` and
   `HasTypeDepFun.app` close `HasType` under a typed application (legacy
   name).
2. Prove `branchApply_HasTypeDep`.  Done: `branchApplyDep_hasType`, over
   `HasTypeDepFun`.
3. Define `StepDep env` with the general iota rule.  Done:
   `Transport/Mltt/StepDep.lean`.
4. Prove subject reduction up to conversion for that rule.

Adding the iota rule to `StepConv` now would be untypable and misleading.

## Full-convention restriction

A same-type iota theorem over an arbitrary `HasType` derivation is not
immediate.  `HasTypeDepFun` is only an application closure over `HasType`,
with no conversion rule identifying a `HasType` typing with a
`HasTypeDepFun` derivation, so iota over the union of the two is still not
stated.  `HasType.roll` and `HasType.case` already use the full-argument
result-index convention and the `branchPi` branch shape, so there is no
second convention to reconcile.

The corrected target is the full-argument convention only:

```text
HasTypeDepFun env Γ br (branchPi …)
+ constructor-argument typings
+ the HasType.roll scrutinee typing
--------------------------------
HasTypeDepFun env Γ (applyMany br (args.drop P))
  (substMany args.reverse (branchTy …))
```

with `StepDep env` carrying the family signature and the full argument-length
condition.  The general rule must not be stated over the union judgment.
