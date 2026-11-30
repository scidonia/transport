# Dependent computation layer

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

## Completed

- `StepDep.iota`: signature-indexed constructor iota.
- `StepDep.beta`: ordinary beta contraction.
- `StepDepCtx`: one-step contextual relation (`ofStep`, `appArg`,
  `caseScrut`).
- `StepDepStar`: reflexive-transitive closure of `StepDepCtx`.
- `StepDepConv`: equivalence closure of `StepDepCtx`, congruence for every
  term former (`pi`, `lam`, `app`, `fix`, `ind`, `roll`, `case`) with the
  list positions lifted by the mutually defined `StepDepConvList`, and
  substitution stable: `StepDepConv.subst0`.
- `stepDep_beta_hasType`, `betaDepConv_preserves_hasType`.
- `stepDep_iota_hasType`, `stepDep_iota_hasTypeConv`.
- `HasTypeDepFun.toDep`.
- `HasTypeDepConv`: typing up to `StepDepConv` on the type, with the
  conversion-aware `case` rule (`HasTypeDepConv.case`).
- `substMany_cons_shift`, `substMany_cons_conv`: the substitution transport
  that splits a cons argument list at its head.
- `caseScrut_hasTypeConv`: a contextual scrutinee step is typed when the
  rewritten scrutinee keeps the same `ind I args` instance.

The primitive rules (beta and iota) are typed. The iota theorem keeps its
`hargs` premise: `HasTypeDep.caseDep` does not contain the branch-telescope
argument typings.

## Conversion congruence, and what remains

`StepDepCtx.appArg` is untyped.  For a dependent application

```text
f : Pi A B
u : A
u' : A
```

the source and target result types are `B[u]` and `B[u']`.  They need not be
equal from the rewrite `u -> u'` alone.  A typed `appArg` therefore needs one
of:

1. **Typed context**: every context layer carries source and target typings.
2. **Conversion congruence**: a proof that `StepDepConv u u'` implies
   `StepDepConv (subst0 u B) (subst0 u' B)`, and congruence under type
   formers and case motives.

The second is available: `StepDepConv` has a congruence constructor for every
term former, and `StepDepConv.subst0` substitutes convertible arguments into a
fixed family by the beta-preimage argument — the same route
`ConvSubst0.stepConv_subst0` takes for `ConvFull`.  What is still missing for
contextual subject reduction is the typed half: a typing assumption for the
context layer a step passes through.

The same applies to `caseScrut`: a case typing may depend on the scrutinee and
its indices, so scrutinee congruence alone does not type the step.
`caseScrut_hasTypeConv` types the step under the added hypothesis that the
rewritten scrutinee is typed at the same `ind I args` instance; the type then
differs only in the scrutinee's position in the motive instance, and
`StepDepConv.subst0` converts it.  Index-changing case preservation is still
open.

## Next layer

- define the typed-context relation on top of the conversion congruence, or
- state contextual subject reduction for the conversion-aware dependent
  judgment.

Only after that can contextual subject reduction and typing up to conversion
be stated without hidden premises.  Progress, SN, confluence, and the
old/dependent judgment merge are outside this layer.
