# Roll result-index convention

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

This note records the convention for a constructor's result indices in `roll`
and the consequences for the transport metatheory.  It is a design record; it
is not a proof.

## The unified expression

`Core.HasType.roll` (`Transport/Mltt/Core.lean`) concludes at

```text
.ind I (args.take sig.params.length
        ++ ctor.indices.map (substMany args))
```

so constructor result indices are substituted by the **full argument list**.
The former `HasTypeDep.rollDep` concluded at the same expression, matching
`WellFormedSigFull`.  Before the judgment was removed the two rules agreed on
the result type of one and the same `roll`, and the old embedding was
type-preserving at the result index.

`HasType.case` types each branch at the
`Π`-telescope `branchPi` over the constructor's argument telescope (the former
`HasTypeDep.caseDep` did the same).  For a nullary constructor the telescope is
empty and the branch type reduces to the motive instantiated at the `roll` term
and the constructor result indices:

```text
substMany
  ([.roll I c (args.take sig.params.length)]
    ++ (ctor.indices.map (substMany (args.take sig.params.length))).reverse)
  C
```

## `Eq`

`Eq_sig` writes its constructor index in full argument order.  With
`args = [A, x]`, `substMany args` reads `var 1` as `x`, so

```text
refl A x = roll 0 0 [A, x] : Eq A x x
```

holds for the same `Eq_sig` as before.  The family index type remains
`[.var 1]`, read at the parameter telescope by `HasType.ind` and
`caseMotiveCtx`, where `var 1` is `A`.

## Constructor index scoping

A constructor result index is scoped by the parameter telescope
(`WellFormedSig`).  That bound is stronger than the full argument list, so
renaming and substitution commute with `substMany args` on result indices
(`ctorIndicesFull_rename`, `ctorIndicesFull_subst`), and the extra constructor
and recursive arguments do not affect them.  The same fact reconciles the case
branch's full-argument substitution with the case result's index arguments;
`caseIota_preserves_hasType` carries `WellFormedSig sig` for that step.

## What remains parameter-only

Data-parameter and family-index telescopes are still read with `substParams`,
i.e. at the parameter telescope in its binding order.  Only the constructor
result indices moved to the full argument list.
