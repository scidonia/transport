# Characterising MLTT: programme

The current development is a fragment: a well-scoped indexed syntax, a
dependent case with constructor telescopes, uniform signatures for
`Nat`/`Vec`/`Fin`/`Eq`, and a positivity gate.  A complete characterisation of
MLTT needs more than more case rules.  It needs a single core with conversion,
metatheory, a model, and the transport theorem for the supercompiler.

This note fixes that spine and the order of work.

## 1. What “characterise” means

A characterisation of MLTT has four faces:

1. **Syntax and typing.**  A well-scoped core with contexts/telescopes and the
   type formers: universes, `Pi`, `Sigma`, identity, inductive families, and
   the eliminators.
2. **Definitional equality.**  A conversion relation with beta, eta, `J`, and
   case computation; typing up to conversion.
3. **Metatheory.**  Weakening, substitution, context morphisms, subject
   reduction, progress, strong normalisation, confluence, canonicity, and
   decidability of conversion/typing.
4. **Semantics.**  A category-with-families model, the term model, initiality,
   and the homotopy/∞-groupoid interpretation of identity; univalence and the
   Cubical model.

The supercompiler and its transport theorem sit on top: a type-preserving
translation of residual programs, justified by the object theory and its
model.

## 2. The core

The programme converges on one core, not the current split:

```text
Tm, Ctx, Env
  var, sort, pi, lam, app, sigma, pair, fst, snd,
  ind, roll, case, rec, refl, J
```

with:

- a **single telescope convention**: parameters, indices, constructor
  arguments, and result indices in the same de Bruijn order;
- well-scoped terms and well-formed signatures;
- conversion in the typing judgment;
- a recursor `rec` with induction hypotheses, not only `case`;
- the identity type as an inductive family or a primitive with `J`.

The current `HasType`/`HasTypeDep` split is transitional.  The target is one
`HasType` over the uniform convention; the old `Eq` proofs become validation
tests for the new core, not a parallel theory.

## 3. Layers and current status

| layer | current | target |
| --- | --- | --- |
| well-scoped terms | `WellScoped`, identity renaming | contexts as telescopes, all formers |
| uniform signatures | `WellFormedSigFull`; `Nat`/`Vec`/`Fin`/`Eq`; gates | all signatures; constructor examples |
| dependent case | `HasTypeDep.caseDep`; constant and `P scrut` motives | self-contained core; recursor with ihs |
| conversion | none | `Conv` with beta/eta/J/case; typing up to `Conv` |
| weakening/substitution | `Eq`-specific; scoped `substMany` algebra; `WellScoped` closure; `CtxMap`; `HasTypeWF` design; scoped `substMany` composition | general for the uniform core |
| subject reduction | none | beta, `J`, case, recursor |
| progress | none | total fragment; canonicity |
| normalisation/confluence | none | SN, confluence, normal forms |
| decidability | none | conversion and typing |
| semantics | Cubical Agda packing; `uaβ`; obstruction over `Eq` | CwF, term model, initiality, HoTT model |
| transport | theorem schema; definitional and beta instances | dependent instance; supercompiler translation |
| supercompiler | first-order reverse derivation | driving/generalisation/folding for the core |

The action/certificate layer is intended to be brand-parameterised; the variants
and what each changes are in
[docs/supercompilation-brands.md](supercompilation-brands.md).

## 4. Metatheory targets

### Dependency correction

The first attempted order was

```text
scoped substitution -> HasTypeWF -> substitution
```

The scoped layer is now available (`WellScoped` closure, `CtxMap`, and
`substMany_subst_of_wellScoped`).  The next step is **general weakening**, not
substitution.  Context extension for `pi`/`lam`/`fix` needs

```text
HasType env Γ t A  ->  HasType env (B :: Γ) (shift t) (shift A)
```

for arbitrary terms, and only the `Eq`-specific weakening proof exists.  The
context-morphism extension needed by substitution is a consequence of that
general weakening.  The corrected order is

1. unify the `roll` result-index convention;
2. general weakening for the full core;
3. `CtxMap` extension under a binder;
4. `HasTypeWF` substitution;
5. `roll`/`case` with signature and motive scope;
6. `TransportData.Subst` and `Congruence` instances.

The first step is a design correction, not a lemma.  `Core.HasType.roll` computes
the result family with

```text
args.take sig.params.length
++ ctor.indices.map (substParams (args.take sig.params.length))
```

so constructor result indices are substituted by **parameters only**.  But
`WellFormedSigFull` scopes constructor result indices by the **full argument
list**, and `HasTypeDep.rollDep` substitutes them with `substMany args`.  A
general `roll` weakening/substitution theorem cannot be stated consistently
until these two conventions agree.

Decision from the roll-convention analysis: keep `Core.HasType.roll` unchanged.
The old parameter-only convention preserves the `Eq`/`J` proofs and the
Eq-specific weakening.  The general old-judgment renaming is now proved in
`Transport/Mltt/HasTypeRenameGeneral.lean`; it needs the missing signature
clause `EnvIndexArity` (constructor result-index count equals the family index
count), with `EnvIndexArity [Eq_sig]` proved.  The statement is

```text
WellFormedEnv env -> Wk ρ Γ Δ -> HasType env Γ t A ->
HasType env Δ (rename ρ t) (rename ρ A)
```

and `HasTypeDep.ofHasType` consumes it.  The full-argument `HasTypeDep.rollDep`
remains the target for the dependent core; migrating `Eq_sig` to `EqDep_sig`
is deferred, not done silently.

The first general step is in place: `WellScoped.mono`, `sigTyListFull`,
`rollIndexArgsFull`, and their rename lemmas under `WellFormedSigFull`
(`Transport/Mltt/SigIndexFull.lean`); `sigTyListFull_subst` and
`rollIndexArgsFull_subst` add the corresponding substitution equations
(`Transport/Mltt/SigIndexSubst.lean`).  General weakening is next, but it has
two remaining dependencies:

1. **Base `HasType` weakening.**  `HasTypeDep.ofHasType` embeds the old
   judgment, and the old `roll` result-index convention is parameter-only.
   Either the convention must be changed or the old weakening must be proved
   separately and supplied to the dependent proof.
2. **Case-motive context weakening.**  `HasTypeDep.caseDep` lives under
   `caseMotiveCtx`; its weakening needs a lemma commuting `ctxExtendMany` and
   `caseMotiveCtx` with a fresh context binder.  The scoped composition lemmas
   are available, but this context lemma is not.

Until those are settled, a full `hasTypeDep_weaken` theorem cannot be stated
without a hypothesis standing in for one of them.  The scoped/substitution and
signature-index layers are complete.

The case-motive blocker is structural, not a missing algebra lemma.  Weakening
adds a fresh binder at index `0` (`B :: Γ`), but `caseMotiveCtx` builds the
index and scrutinee binders by **prepending** to `Γ`.  The weakened motive
context has the shape

```text
scrutinee :: indices ++ B :: Γ
```

while `caseMotiveCtx Γ` is

```text
scrutinee :: indices ++ Γ
```

The fresh binder is inserted **between the index telescope and `Γ`**, not
prepended and not appended.  The list representation can represent the result,
but the context operations and lookup/weakening lemmas need an insertion at
`indices.length`; `ctxExtend`/`ctxExtendMany` provide only prepending.

This is the context-operation gap.  `Transport/Mltt/ContextInsert.lean` now
supplies `Ctx.insertAt` and proves the lookup, `ctxExtendMany`, and
`caseMotiveCtx` insertion lemmas.  `Transport/Mltt/CaseMotiveCtxWk.lean`
proves the corrected case-motive weakening statement `caseMotiveCtx_wk_insert`
with parameters shifted by `Tm.shift 1 0`; the literal
`params.map (Tm.rename ρ)` statement is false because parameters point into
`Γ`, not into the motive prefix.


The order matters because each layer consumes the previous one.

1. **Telescope contexts.**  A context is a telescope; lookup, weakening, and
   substitution are telescope operations.  This replaces the positional
   `ctxExtendMany` workarounds.
2. **General weakening and substitution.**  For every term former, including
   `roll` and `case`; result indices substitute the full argument list.
3. **Conversion.**  A congruence generated by beta/eta, `J`, and case
   computation; conversion is stable under weakening and substitution.
4. **Subject reduction.**  Every step preserves typing; the branch context of a
   case/recursor is the constructor telescope, with induction hypotheses for
   the recursor.
5. **Progress and canonicity.**  For the total fragment, closed normal forms are
   canonical; the empty and unit families behave.
6. **Strong normalisation and confluence.**  The standard reducibility/
   logical-predicate route, or a normalisation-by-evaluation model for the
   fragment.  Confluence is needed for conversion decidability.
7. **Decidability.**  Conversion and typing for the fragment; a certificate
   checker for the supercompiler can rely on it.

## 5. Semantics

The semantic face is not decoration; it is what makes the transport theorem
meaningful.

- **CwF**: contexts, types, terms, comprehension, `Pi`, `Sigma`, identity,
  inductive families.
- **Term model**: the syntax forms the initial CwF with the type formers.
- **HoTT**: identity as a path object; the family fibration; transport along a
  path; univalence.  The Cubical Agda work (`cubical/Packing.agda`,
  `cubical/Coherence.agda`) is the current type-level experiment.
- **Obstruction**: univalence cannot be added over Lean’s proof-irrelevant
  `Eq`; the Cubical path equality is the separate regime.

A complete characterisation proves the term model is initial and the intended
HoTT model interprets the same core.  The current repository has neither the
CwF nor the initiality theorem.

## 6. Transport and supercompilation

The transport theorem is the correctness condition for a type-preserving
supercompiler:

```text
source program t : A
residual program sc(t) : A'
transport : A' -> A   (or a path/equivalence)
```

The programme needs:

1. a process graph for driving, generalisation, folding, and residualisation
   over the core;
2. a type translation for residual programs;
3. a logical relation or contextual equivalence between source and residual
   programs;
4. the transport theorem instantiated at the translation;
5. a first-order certificate checker for the fragment, with the dependent
   checker to follow.

The current first-order reverse certificate/derivation is the validation
case; the dependent instance is open.  The equivalence layer — definitional,
contextual, logical, bisimulation/Howe, and HoTT type equivalence — is fixed in
[docs/equivalence.md](equivalence.md).  The full supercompiler-correctness
obligations (T1--T10) and their current status are in §13 of that note.

## 7. Milestones

| milestone | acceptance |
| --- | --- |
| M1 | self-contained `HasType` over the uniform core, with `rollDep`/`caseDep` and no `ofHasType` dependency |
| M2 | typing of `VecDep.cons` and a `Vec`/`Fin` case |
| M3 | `Conv` and typing up to conversion; beta/J/case subject reduction |
| M4 | general weakening/substitution; telescope contexts |
| M5 | progress, SN, confluence, canonicity, decidability for the fragment |
| M6 | CwF/term model/initiality; HoTT interpretation |
| M7 | dependent supercompiler and transport theorem; the T1--T10 correctness obligations in `docs/equivalence.md` §13; certificate design in `docs/certified-supercompiler.md` |
| M8 | paper: transport, supercompilation, and the HoTT reading |

The current commits are the start of M1: the uniform signatures and their
gate are checked; the dependent case and motive are present as a separate
relation.  The next concrete step is the typed `VecDep.cons` through
`rollDep`, then the self-contained core.

## 8. Boundary of the current claims

- The old `HasType` has `Eq` `J`/weakening and beta on the function fragment;
  it has a nullary-only `case` and the parameter-only result-index convention.
- `HasTypeDep` has a dependent case and `rollDep`, but no own `pi`/`lam`/`app`
  rules; it depends on `ofHasType`.
- `WellFormedSigFull`/`Conventions.lean` start the uniform convention; four
  signatures and their gates are checked.
- No conversion, subject reduction, progress, SN, confluence, canonicity,
  decidability, CwF, initiality, or dependent supercompiler is claimed.

## Resolved: dependent case renaming

`hasTypeDep_rename_general` is proved in
`Transport/Mltt/HasTypeDepRename.lean` under

```text
WellFormedEnv env
WellFormedEnvFull env
EnvIndexArity env
EnvBranchOrdered env
Wk ρ Γ Δ
```

The branch telescope is depth-aware (`branchRawTys`, `branchDepthSub`,
`branchEntry`, `branchTys`, `branchTy`), and `caseDep` types branches at
`branchPi` with `branchLam` values.  `EnvBranchOrdered` is the additional
signature condition: the raw argument type at position `j` may mention only the
data parameters and earlier constructor arguments.  It is proved for `Unit_sig`
and the `NatDep`/`VecDep`/`FinDep`/`EqDep` signatures.

Remaining for full substitution: the general old-judgment substitution theorem
and branch-telescope substitution lemmas; these are in progress.

## Resolved: general old-judgment substitution

`hasType_subst_general` is proved in
`Transport/Mltt/HasTypeSubstGeneral.lean`:

```text
WellFormedEnv env
EnvIndexArity env
CtxMap env σ Γ Δ
HasType env Γ t A
--------------------------------
HasType env Δ (t[σ]) (A[σ])
```

It covers `var`, `sort`, `pi`, `lam`, `app`, `ind`, `roll`, and `case`, with
no extra hypothesis on the context morphism.  `pi`/`lam` use `CtxMap.extend`;
`case` extends the morphism through `caseMotiveCtx`; `roll` keeps the old
parameter-only convention and uses the scoped signature lemmas.

The next theorem is `HasTypeDep` substitution over the depth-aware branch
telescope, using `branchPi_subst` and the full-argument signature substitution
lemmas.
