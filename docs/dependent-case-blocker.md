# The former `caseDep` renaming blocker

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

For the former `HasTypeDep` judgment, weakening/renaming was **false as stated**
for non-nullary constructors.  The obstruction was the `caseDep` branch rule,
not the motive context.  The resolution was the depth-aware branch telescope
now used by `HasType.case`; this note records the blocker and the design that
replaced the relation.

## Counterexample shape

A family with parameters, one index, and a constructor carrying a parameter
(`My_sig` with one constructor argument and one result index) admits

```text
HasTypeDep env [] (
  case 1 1
    (roll 1 0 [Nat, sort 0, Nat])
    (.ind 1 [Nat, sort 0, var 1])
    [.roll 1 0 [Nat, sort 0, var 0]])
  (.ind 1 [Nat, sort 0, Nat])
```

but the term renamed by `ρ k = k + 1` is not typable at the renamed type.
The branch obligation lands in

```text
branchCtx [] 1 ctor [Nat, sort 0] = [sort 1]
```

and needs `var 1`, but `ctxLookup [sort 1] 1 = none`.

The refutation is machine-checked; no `sorry`, axioms beyond
`propext`/`Quot.sound`, and the environment satisfies `WellFormedEnv`,
`WellFormedEnvFull`, and `EnvIndexArity`.

## Root cause

The former `HasTypeDep.caseDep` typed the branch `br` **in `Γ`**, with type
`branchTy`, which contains the constructor-telescope variables `branchVars`
free.  A renaming of the case term renamed branches with the *outer* `ρ`,
while the branch typing was under the constructor telescope:

```text
ihbranch : HasTypeDep ... (rename (upRenN branchLen ρ) br) ...
goal     : HasTypeDep ... (rename ρ br) ...
```

`Wk ρ Γ Δ` does not lift to the branch context, and the motive depth uses
`sig.indices.length + 1`, not `1 + sig.indices.length + branchLen`.

## Fixes

1. **Rule change (principled).**  Type the branch under
   the old `branchCtx Γ I ctor params`, or represent it as a telescope abstraction over
   the constructor arguments, so branch renaming uses the matching
   `upRenN branchLen ρ` and `Wk` lifts structurally.
2. **Nullary restriction (fallback).**  Require all constructors to have
   `paramTys = []` and `recArgs = []`; then the old `branchCtx Γ = Γ` and
   `branchLen = 0`.  This is a fragment, not the dependent case.
3. **Telescope contexts.**  Carry branch telescope length in the syntax so
   `Tm.rename` can rename branch `c` by its own depth.  This is the same
   telescope-context redesign noted in `docs/mltt-programme.md`.

The `HasType` general renaming is unaffected; the obstruction was only the
former `HasTypeDep.caseDep` with non-nullary constructors.


## Chosen design

Use a **branch telescope abstraction**:

```text
branchTys I ctor params : List Tm
branchPi  I c ctor params C =
  branchTys.foldr pi (branchTy I c ctor params C)
branchLam I ctor params br =
  branchTys.foldr lam br
```

The chosen rule types the branch at `branchPi`, not in `branchCtx`; it is now
`HasType.case`.  The branch is a lambda telescope, so the
constructor-telescope variables are bound and `Tm.rename` uses `upRenN`
automatically; no per-branch arity metadata is needed.

This replaces the false branch-context-only rule.


## Depth-aware telescope correction

A lambda branch is necessary but not sufficient.  The naive

```text
branchPi I c ctor params C =
  branchTys.foldr pi (branchTy ... C)
```

is depth-wrong: `branchTys`/`branchTy` apply `substMany params` at depth 0,
while `Tm.rename` lifts telescope entry `j` with `upRenN j ρ`.  A
data-parameter reference then shifts on one side only.

The telescope must be built depth-aware:

- entry `j` substitutes
  `(params.map (Tm.shift j 0)) ++ branchVars j` into the `j`-th raw type;
- the branch tail at depth `L` substitutes the same way and uses
  `Tm.shift L (n+1) C` for the motive;
- signatures need a telescope-ordering invariant: an argument type at position
  `j` is scoped by `P + j` and may not reference a later constructor argument.
  `WellFormedSigFull` alone does not imply this.

Without this, the branch-IH proof needs a false type identity even though the
case rule itself is well-typed.  The protocol is not to add that false identity
as a hypothesis, but to fix `branchTys`/`branchTy`.
