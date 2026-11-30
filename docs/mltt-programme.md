# Characterising MLTT: programme

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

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

The split is resolved: `HasType` is the single core over the uniform
convention; the old `Eq` proofs are validation tests for it.  The former
`HasTypeDep` is removed.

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

1. unify the `roll` result-index convention (done);
2. general weakening for the full core;
3. `CtxMap` extension under a binder;
4. `HasTypeWF` substitution;
5. `roll`/`case` with signature and motive scope;
6. `TransportData.Subst` and `Congruence` instances.

The first step is a design correction, now made.  `Core.HasType.roll` and
`HasTypeDep.rollDep` both compute the result family with

```text
args.take sig.params.length
++ ctor.indices.map (substMany args)
```

so constructor result indices are substituted by the **full argument list**.
`Eq_sig`'s constructor index is written in that order, and the `Eq`/`J` proofs
keep their meaning.  Data-parameter and family-index telescopes are still read
with `substParams`; see `docs/roll-convention.md`.  The general old-judgment
renaming is proved in `Transport/Mltt/HasTypeRenameGeneral.lean` and needs the
signature clause `EnvIndexArity` (constructor result-index count equals the
family index count), with `EnvIndexArity [Eq_sig]` proved.  The statement is

```text
WellFormedEnv env -> Wk ρ Γ Δ -> HasType env Γ t A ->
HasType env Δ (rename ρ t) (rename ρ A)
```

`HasTypeDep` no longer consumes it: the dependent judgment derives its own
renaming, and the old-judgment embedding is gone.  Migrating `Eq_sig` to
`EqDep_sig` is still deferred.

The first general step is in place: `WellScoped.mono`, `sigTyListFull`,
`rollIndexArgsFull`, and their rename lemmas under `WellFormedSigFull`
(`Transport/Mltt/SigIndexFull.lean`); `sigTyListFull_subst` and
`rollIndexArgsFull_subst` add the corresponding substitution equations
(`Transport/Mltt/SigIndexSubst.lean`).  General weakening is next; two
dependencies were identified:

1. **Base `HasType` weakening.**  `HasType.roll` now substitutes the full
   argument list, so the old and dependent rules agree on a roll's result
   type; the general old-judgment weakening is proved in
   `HasTypeRenameGeneral.lean`.  The embedding that used to consume it is
   gone: see "Resolved: the dependent core is self-contained" below.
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
| M1 | single self-contained `HasType` over the uniform core, with full-argument `roll` and `branchPi` `case` |
| M2 | a `Vec`/`Fin` case validation witness; no general recursor yet |
| M3 | `Conv` and typing up to conversion; beta/J/case subject reduction (dependent beta and the StepDep beta rule done) |
| M4 | general weakening/substitution; telescope contexts |
| M5 | progress, SN, confluence, canonicity, decidability for the fragment |
| M6 | CwF/term model/initiality; HoTT interpretation |
| M7 | dependent supercompiler and transport theorem; the T1--T10 correctness obligations in `docs/equivalence.md` §13; certificate design in `docs/certified-supercompiler.md` |
| M8 | paper: transport, supercompilation, and the HoTT reading |

The current commits are the start of M1: the uniform signatures and their
gate are checked; the dependent case and motive are present as a separate
relation.  `VecDep.cons` is typed through `rollDep`
(`Transport.Mltt.Conventions.vecDep_cons_hasType`) as a validation witness, not
a metatheorem.  The dependent core is now self-contained — `HasTypeDep` carries
its own term formers and `rollDep`/`caseDep`, with no `ofHasType` — so the next
step is the general weakening statement.

## 8. Boundary of the current claims

- The old `HasType` has `Eq` `J`/weakening and beta on the function fragment;
  its `case` types branches at the dependent `branchPi` telescope, and its
  `roll` reads constructor result indices at the full argument list, as
  `rollDep` does.
- `HasTypeDep` has its own `var`/`sort`/`pi`/`lam`/`app`/`ind` rules plus
  `rollDep` and `caseDep`, and no embedding of the old judgment.  Its renaming
  is `hasTypeDep_rename_general`, under `WellFormedEnv`, `WellFormedEnvFull`,
  `EnvIndexArity`, and `EnvBranchOrdered`; its substitution,
  `hasTypeDep_subst_general`, is stated over the dependent context morphism
  `CtxMapDep`, because the old `CtxMap` types a substituted variable by
  `HasType` and that is not a `HasTypeDep` derivation.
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

The substitution counterpart is proved in the next section; the
branch-telescope step is `branchPi_subst` in `Transport/Mltt/BranchPiSubst.lean`.

## Resolved: general old-judgment substitution

`hasType_subst_general` is proved in
`Transport/Mltt/HasTypeSubstGeneral.lean`:

```text
WellFormedEnv env
EnvIndexArity env
EnvBranchOrdered env
CtxMap env σ Γ Δ
HasType env Γ t A
--------------------------------
HasType env Δ (t[σ]) (A[σ])
```

It covers `var`, `sort`, `pi`, `lam`, `app`, `ind`, `roll`, and `case`, with
no extra hypothesis on the context morphism.  `pi`/`lam` use `CtxMap.extend`;
`case` extends the morphism through `caseMotiveCtx`; `roll` reads constructor
result indices at the full argument list and uses the scoped signature lemmas.

`hasTypeDep_subst_general` is that theorem for `HasTypeDep`, over the
depth-aware branch telescope; its statement is in the resolved section below.

## Resolved: the dependent core is self-contained

`HasTypeDep` in `Transport/Mltt/Dependent.lean` has no `ofHasType`
constructor: the old judgment is not embedded, and every rule is a dependent
rule — `var`, `sort`, `pi`, `lam`, `app`, `ind`, `rollDep`, `caseDep`.  The
examples that used the embedding (`unit_caseDep`, `unit_caseDep_motive`,
`stepDep_iota_unit`, `vecDep_cons_hasType`) are typed directly through those
rules, through `unitVal_hasTypeDep` for the unit value.  The old-judgment
`unitVal_hasType` had no consumer once the embedding was gone and is removed;
the old `HasType.roll` rule remains exercised by the `J`/case-iota proofs and
by the old-judgment renaming/substitution theorems.

`hasTypeDep_rename_general` and `hasTypeDep_subst_general` follow by induction
on the dependent derivation alone:

```text
WellFormedEnv env
WellFormedEnvFull env
EnvIndexArity env
EnvBranchOrdered env
Wk ρ Γ Δ                     (renaming)
CtxMapDep env σ Γ Δ          (substitution)
HasTypeDep env Γ t A
--------------------------------
HasTypeDep env Δ (rename ρ t) (rename ρ A)   (renaming)
HasTypeDep env Δ (t[σ]) (A[σ])
```

`CtxMapDep env σ Γ Δ` is
`∀ x A, ctxLookup Γ x = some A → HasTypeDep env Δ (σ x) (A[σ])`, with
`CtxMapDep.id` its identity instance.  It is not the old `CtxMap`: the variable
rule has only the image's dependent typing available, and the old judgment's
typing of an arbitrary term is not a `HasTypeDep` derivation.  Extending the
morphism under a binder weakens the tail's derivation with
`hasTypeDep_rename_general`; `ctxExtendMany_CtxMapDep` and
`caseMotiveCtx_CtxMapDep` lift it through the telescope and motive contexts.
