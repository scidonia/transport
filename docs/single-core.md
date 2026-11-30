# Single typing core

`Transport.Mltt.HasType` is the only typing judgment.  The former
`HasTypeDep` inductive has been removed.

The unified rules are:

```text
HasType.var, sort, pi, lam, app, ind
HasType.roll      -- result indices use ctor.indices.map (substMany args)
HasType.case      -- every branch is typed at branchPi I c ctor (args.take P) C
```

The old nullary-only `case` premise (`ctor.paramTys = []`, `ctor.recArgs = []`)
is gone.  A non-nullary constructor's branch is typed at its full argument
telescope, so the old rule can no longer ignore an untyped branch.

## Legacy names

The following names are kept for continuity but no longer denote a separate
judgment:

- module names `HasTypeDepRename`, `HasTypeDepSubst`, `HasTypeDepConv`;
- inductive `HasTypeDepFun` (application closure over `HasType`);
- `HasTypeDepConv` (typing up to `StepDepConv`);
- theorem names such as `hasTypeDep_rename_general`,
  `hasTypeDep_subst_general`, `unitVal_hasTypeDep`, `unit_caseDep`;
- `HasTypeDepConv.ofHasType`.

References to `rollDep` or `caseDep` in older documents are historical names
for `HasType.roll` and `HasType.case`.  The removed equivalence module
`HasTypeEquiv.lean` no longer exists.
