# Dependent basis: the metatheory a full supercompiler needs

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

The transport theorem is the correctness condition for a supercompiler on
Martin-Löf type theory.  It is not the supercompiler.  This note records the
metatheory that a full dependent supercompiler requires, what the current
development has, and the order in which the missing layers are built.

> **Status.** This is the stage-B design record as it stood before the scope
> predicates and the general renaming/substitution theorems were built.  The
> general old-judgment theorems (`hasType_rename_general`,
> `hasType_subst_general`) and their dependent counterparts are now proved;
> `docs/formalization.md` and `docs/mltt-programme.md` record the current
> boundary.  In particular the old `HasType.case` now types branches at the
> dependent `branchPi` telescope, shared with the former
> `HasTypeDep.caseDep`, so the nullary restriction described in section 4 no
> longer exists.

## 1. The gap in the indexed core

`Transport/Mltt/Core.lean` fixes the syntax, renaming, substitution,
signatures, and the typing judgment.  Its indexed rules use `substMany`:

```text
ind I args       : substMany args (substParams params (Ty I))
roll I c args    : substMany args (ctor type)
case I n ...     : substMany args (substParams params (branch type))
```

`substMany xs t` replaces variables `0 .. xs.length - 1`.  Renaming commutes
with it only when every free variable of `t` is below `xs.length`:

```text
substMany (xs.map (rename ρ)) t = rename ρ (substMany xs t)
```

The current `IndSig` has no such bound on its parameter, index, or constructor
types.  General weakening therefore cannot be proved for the `ind`, `roll`,
and `case` rules, and the existing weakening proof is specialised to the `Eq`
signature.  This is the first obstruction to the full basis.

## 2. What is in place

`Transport/Mltt/Scoped.lean` introduces the missing notion of scope:

* `WellScoped d t` is an inductive predicate: every free variable of `t` is
  below `d`; the depth increases under `pi`, `lam`, and `fix`, and the `case`
  motive is scoped at `d + n + 1` because it binds the `n` indices and the
  scrutinee.
* `rename_upRenN_of_wellScoped` proves that the identity renaming below the
  depth fixes a well-scoped term.
* `upRenN_add` proves the composition law for the depth renaming used by the
  `case` motive.
* `WellFormedSig` and `WellFormedEnv` state the telescope invariant for
  signatures and environments; `eq_sig_wellFormed` and `wellFormedEnv_Eq`
  verify it for the `Eq` signature and its environment.
* `substMany_rename_of_wellScoped` commutes renaming with `substMany` when
  the substituted term is scoped by the substitution length.

The signature invariant is proved for `Eq`, but it is not yet used by a
general weakening proof; that proof is the next stage and will test the
invariant for arbitrary signatures.

## 3. The staged basis

| stage | target | depends on |
| --- | --- | --- |
| B1 | well-scoped terms; identity renaming below the depth | done |
| B2 | `WellFormedSig` for the `Eq` signature and its environment | B1 |
| B3 | `substMany_rename` under a scope bound | B1 |
| B4 | general weakening and substitution for the full `HasType` | B2, B3 |
| B5 | context morphisms; `caseMotiveCtx` commutation | B4 |
| B6 | conversion and definitional equality; conversion is a congruence | B4 |
| B7 | subject reduction for beta, `J`, and `case` | B5, B6 |
| B8 | progress for the total fragment | B7 |
| B9 | strong normalisation and confluence | B7 |
| B10 | logical relation or contextual equivalence | B8, B9 |
| B11 | supercompiler translation and its transport theorem | B10 |

B4 is the immediate target, but it is not a direct patch to the existing
`Weaken.lean`; section 4 records the two core limitations.  B5 is where the
`case` motive's context extension has to commute with weakening.  B6--B10 are
the object-theory metatheory.  B11 is the supercompiler itself.

## 4. B4 obstruction in the current core

A direct general weakening proof is blocked by the shape of the current
typing rule, not only by missing lemmas.

1. The original `HasType.case` checked each branch at an instance of the
   motive, so it could only eliminate constructors without arguments.  The case
   rule now types every branch at the `Π`-telescope `branchPi` over the
   constructor's argument telescope, shared with the former
   `HasTypeDep.caseDep`: the branch is checked in the original context `Γ`,
   and its result is the motive at the constructor's result indices and the
   `roll` term.  `Transport/Mltt/Dependent.lean` no longer carries a separate
   relation: the dependent `case` rule is `HasType.case` and the dependent
   `roll` rule is `HasType.roll`, and `unit_caseDep` is a legacy theorem name
   over that judgment.  It is a
   concrete derivation: a one-constructor family with a type parameter, a
   branch telescope `[A : sort 1]`, and the constant motive `sort 1`.

   A dependent motive exposes a second core issue: `HasType.roll` used to
   compute the result indices with `substParams params`, which substitutes only
   the data parameters.  A constructor index depending on a constructor
   argument (for example `cons n a v : Vec A (suc n)`) was therefore left
   uninstantiated.  The old judgment now uses the same full-argument convention
   as the former `HasTypeDep.rollDep` and substitutes the full argument list
   with `substMany args`, and `branchTy` substitutes the branch arguments into
   the constructor indices.
   `unit_caseDep_motive` exercises the result: `P : Unit -> Type`,
   `p (A) : P (Unit.c A)`, motive `P scrut`, branch `p A`.  It is stated
   conditionally on the environment gate, the scrutinee, and the motive
   typing, so it isolates the dependent motive and branch construction from
   the positivity computation.
2. `caseMotiveCtx` uses `ctxExtendMany`, which shifts each type as it adds
   the next index.  The weakening renaming for a multi-index motive is
   therefore not a single `upRenN`; it depends on the position in the
   telescope.  The `Eq` proof works around this with `caseMotiveCtxEq`,
   specialised to `params.length = 2` and a one-index family.  A general
   proof needs either a telescope predicate with a context-morphism lemma,
   or a context representation that does not shift the tail.

The next stage is therefore:

1. ~~add a dependent `case` rule~~ — done: the rule is `HasType.case`, over
   the branch telescope in `Transport/Mltt/Core.lean`;
2. ~~prove weakening and substitution for the dependent judgment~~ — done:
   the general theorems are `hasType_rename_general` and
   `hasType_subst_general`, and the legacy-named `hasTypeDep_rename_general`
   and `hasTypeDep_subst_general` state the same results over `HasType`;
3. the former separate relation was folded into `HasType`, so the B4
   obligations are stated once, over `HasType`.

The checked B1--B3 layer remains useful: it supplies the scope predicate
and the `substMany` commutation the new case rule needs.

## 5. Scope of the checked layer

The checked results are B1--B3 plus the dependent case rule and its
concrete instance:

```text
Transport.Mltt.Scoped.rename_upRenN_of_wellScoped
Transport.Mltt.Scoped.eq_sig_wellFormed
Transport.Mltt.Scoped.wellFormedEnv_Eq
Transport.Mltt.Scoped.substMany_rename_of_wellScoped
Transport.Mltt.Dependent.unitVal_hasTypeDep
Transport.Mltt.Dependent.unit_caseDep
Transport.Mltt.Dependent.Motive.pval_hasType
Transport.Mltt.Dependent.Motive.unit_caseDep_motive
```

They say that a term scoped by `d` is fixed by the identity renaming below
`d`, that the `Eq` signature and its environment satisfy the telescope
invariant, that renaming commutes with `substMany` for scoped terms, and
that the dependent case types a constant and a dependent motive through the
constructor telescope.  They do not say that weakening holds for an arbitrary
well-formed environment, that conversion is stable, or that a supercompiler
exists.
`HasType.case` is a typing rule, not a weakening theorem; the general renaming
and substitution results are recorded in `docs/formalization.md`.  The
remaining statements are the later stages above, and each needs its own proof.

## 6. Why this order

The supercompiler's residual program lives in a translated context.  Before
the translation can be typed, the object theory must have:

1. a well-formed context and signature invariant;
2. general renaming and substitution;
3. a conversion relation that is stable under those operations;
4. subject reduction for the steps the supercompiler performs.

Only then can a logical relation relate source and residual programs, and only
then can the transport theorem be instantiated at the supercompiler's
translation.  Proving the supercompiler first would leave the type-preservation
claim without the lemmas it needs.

## 7. Relation to the transport theorem

`Transport/Spec.lean` states the transport data and the theorem schema.  The
definitional instance and the beta instance are checked.  The indexed and
dependent instances await B4--B7.  The Cubical Agda development supplies the
univalent/type-level packing used by the HoTT interpretation; it is not a
replacement for the object-theory metatheory.

The dependent case rule is `HasType.case`.  General weakening and substitution
for the single judgment are proved (`hasType_weaken_general`,
`hasType_subst_general`), so B4 is no longer blocked on a second relation.

### Uniform signature convention

`Transport/Mltt/Conventions.lean` starts the signature layer for the single
`HasType` judgment:

* `WellFormedSigFull` scopes constructor result indices by the **full**
  argument list, unlike the original `WellFormedSig`;
* `NatDep_sig`, `VecDep_sig`, `FinDep_sig`, and `EqDep_sig` are the first
  signatures in that convention;
* `natDep_wellFormed`, `vecDep_wellFormed`, `finDep_wellFormed`, and
  `eqDep_wellFormed` are checked;
* `strictlyPositive` is checked for `NatDep`, `VecDep`, `FinDep`, and
  `EqDep`, with the corresponding `lookupIndStrict` gates;
* a typed constructor through `HasType.roll` is the next step;
* the original `Eq_sig` remains for the old `HasType` proofs.

The convention is: data parameters and indices are telescopes in binding
order; constructor argument types, recursive index arguments, and constructor
result indices are all scoped by the full argument list; `HasType.roll` and
`branchTy` substitute that full list.  The old `substParams` convention is not
mixed into this judgment.
