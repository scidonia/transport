# Dependent computation layer

## Completed

- `StepDep.iota`: signature-indexed constructor iota.
- `StepDep.beta`: ordinary beta contraction.
- `StepDepCtx`: one-step contextual relation (`ofStep`, `appArg`,
  `caseScrut`).
- `StepDepStar`: reflexive-transitive closure of `StepDepCtx`.
- `StepDepConv`: equivalence closure of `StepDepCtx`.
- `stepDep_beta_hasType`, `betaDepConv_preserves_hasType`.
- `stepDep_iota_hasType`, `stepDep_iota_hasTypeConv`.
- `HasTypeDepFun.toDep`.
- `HasTypeDepConv`: typing up to `StepDepConv` on the type.

The primitive rules (beta and iota) are typed. The iota theorem keeps its
`hargs` premise: `HasTypeDep.caseDep` does not contain the branch-telescope
argument typings.

## Not proved: contextual type preservation

`StepDepCtx.appArg` is untyped.  For a dependent application

```text
f : Pi A B
u : A
u' : A
```

the source and target result types are `B[u]` and `B[u']`.  They need not be
equal or convertible from the rewrite `u -> u'` alone.  A typed
`appArg` therefore needs one of:

1. **Typed context**: every context layer carries source and target typings.
2. **Conversion congruence**: a proof that `StepDepConv u u'` implies
   `StepDepConv (subst0 u B) (subst0 u' B)`, and congruence under type
   formers and case motives.

Neither is available.  Adding a `appArg` preservation theorem without one of
them would be false for dependent functions.

The same applies to `caseScrut`: a case typing may depend on the scrutinee and
its indices.

## Next layer

- define the typed-context relation, or
- prove `StepDepConv` congruence under substitution/type formers.

Only after that can contextual subject reduction and typing up to conversion
be stated without hidden premises.  Progress, SN, confluence, and the
old/dependent judgment merge are outside this layer.
