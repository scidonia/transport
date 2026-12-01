# Transport metatheory roadmap

This roadmap covers the metatheory layer after the single typing core and
full-core progress. Items are independent only where the dependency graph says
so; `C2` consumes the conversion judgment from `C1`, and `C3` consumes both.
`D1` is an independent documentation/API-vocabulary item. `H1` is the first
observation/localization item: it formalizes the quotient statement behind
“supercompilation reaches more terms but observes the same structure”, without
claiming a full HoTT model.

## Aim

The aim is not only type-preserving supercompilation. It is to describe
supercompilation as a family of **accessible transformations** on a directed
reduction graph and to prove that the extra transformations do not change the
observable structure after closure.

Let `R` be ordinary reduction (beta, iota, …) and `S` the supercompilation
graph, with `R ⊆ S`. `S` adds compute, generalise, and fold edges. Folding can
return to an earlier configuration, so `S` is not a well-founded reduction
relation with a larger result set; it is a graph with cycles. The mathematical
object is therefore a quotient/localization, not a superset of reduction.

The intended statement is:

> If every `S` edge is certified to lie in the equivalence closure of `R`,
> then `EqvGen S = EqvGen R`; every observation invariant on `R` factors
> through both quotients, and the `π0`/shape layer is unchanged.

The homotopy reading is that reduction and supercompilation present the same
observable groupoid up to localization: folds and generalisations add paths,
not new observable components. A full HoTT claim requires a model in which
those paths are identity paths and transport is the identity-type transport;
the first item, `H1`, proves only the quotient/`π0` layer and states that
boundary explicitly. The CwF/∞-groupoid model and the full transport theorem
for the supercompiling graph remain open.

The collector is `dag/transport-mltt`, based on `origin/main`. Items deliver by
branch into the collector; no final pull request is authorized by this roadmap.
CI is advisory: the item gate and the conductor's collector gate are the
evidence.

## Interfaces

- `C1` produces a typed-conversion judgment and its soundness theorems.
- `C2` consumes that judgment to type derivational contextual steps.
- `C3` consumes `C1` and `C2` to type index-changing case scrutiny.
- `D1` produces current documentation and legacy-name labels; it consumes no
  code item.
- `H1` produces an abstract transformation graph, equivalence closure, and
  observation factorization theorem; it consumes only the core relations and
  does not depend on the typed-reduction items.

## Items

| id | outcome | depends on |
| --- | --- | --- |
| C1 | A sound typed-conversion judgment resolves or explicitly bounds the conversion-aware application obstruction. | — |
| C2 | A derivational `StepDepTyped` has beta/iota/appFun/appArg/caseScrut constructors and subject reduction from source typing. | C1 |
| C3 | Index-changing `caseScrut` is typed under an explicit typed-context or index-conversion premise. | C1, C2 |
| D1 | Current docs and API vocabulary no longer present removed `HasTypeDep` names as current. | — |
| H1 | For a transformation graph with reduction `R` and supercompilation `S`, if `R ⊆ S` and every `S` edge lies in `EqvGen R`, then `EqvGen S = EqvGen R` and every observation invariant on `R` factors through both quotients. | — |
| R1 | Named residual definitions, calls/returns, folding as a recursive call to an ancestor, guardedness, and a concrete instance. | — |
| H2 | A 2-category of 1-transformers and 2-cell certificates, with the coherence obligations stated explicitly. | — |
| H3 | Concrete 0-, 1-, and 2-level supercompilation examples on real outputs. | H2, R1 |
| H4 | A 2-groupoid localization at the pi1 level. | H2, H3, R1 |
| H5 | A 1-truncated CwF/groupoid semantics for the certificate calculus. | H2, H4, R1 |
| H6 | 2-transformers, 3-cell coherence, and a concrete higher-supercompilation example. | H2, H3, H4, R1 |

```json
{
  "version": 1,
  "collector": "dag/transport-mltt",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "items": [
    {
      "id": "C1",
      "title": "Sound typed conversion",
      "outcome": "A typed-conversion judgment is defined and its typing/type-former soundness is proved sufficiently to resolve or explicitly bound the conversion-aware application obstruction; no unsound HasTypeDepConv.app rule is added.",
      "dependsOn": [],
      "ownedPaths": [
        "Transport/Mltt/HasTypeDepConv.lean",
        "Transport/Mltt/TypedConv.lean",
        "docs/typed-conversion.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/c1-typed-conversion",
      "evidence": [
        "kernel-checked typed-conversion soundness statements",
        "explicit statement of the remaining appFun obstruction or its resolution",
        "nix develop -c lake build succeeds with no sorry or axiom",
        "no unsound HasTypeDepConv.app constructor"
      ],
      "commit": "Add a sound typed conversion judgment"
    },
    {
      "id": "C2",
      "title": "Derivational typed reduction",
      "outcome": "StepDepTyped is a derivational relation with beta, iota, appFun, appArg, and same-instance caseScrut constructors, and subject reduction from source typing is proved without a target-typing field.",
      "dependsOn": [
        "C1"
      ],
      "ownedPaths": [
        "Transport/Mltt/StepDepTyped.lean",
        "Transport/Mltt/StepDepTypedRel.lean",
        "Transport/Mltt/HasTypeDepConv.lean",
        "docs/typed-reduction.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/c2-typed-reduction",
      "evidence": [
        "derivational StepDepTyped constructors for beta, iota, appFun, appArg, caseScrut",
        "subject-reduction theorem from source typing without a stored target-typing field",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Add derivational typed reduction"
    },
    {
      "id": "C3",
      "title": "Index-changing case scrutiny",
      "outcome": "caseScrut is typed when the scrutinee changes family indices, under an explicit typed-context or index-conversion premise that is not hidden in the untyped closure.",
      "dependsOn": [
        "C1",
        "C2"
      ],
      "ownedPaths": [
        "Transport/Mltt/CaseScrutTyped.lean",
        "Transport/Mltt/CaseScrutIndexed.lean",
        "docs/indexed-case.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/c3-indexed-case",
      "evidence": [
        "kernel-checked indexed caseScrut statement with its typed-context or index-conversion premise",
        "same-instance caseScrut remains available",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Type index-changing case scrutiny"
    },
    {
      "id": "D1",
      "title": "Legacy vocabulary cleanup",
      "outcome": "Current documentation and README describe HasType as the only typing judgment; remaining HasTypeDep names are explicitly labelled legacy rather than current.",
      "dependsOn": [],
      "ownedPaths": [
        "README.md",
        "docs/single-core.md",
        "docs/dependent-basis.md",
        "docs/dependent-case-blocker.md",
        "docs/general-iota-boundary.md",
        "docs/dependent-pi-certificate.md",
        "docs/step-boundary.md",
        "docs/mltt-programme.md",
        "docs/formalization.md",
        "docs/dependent-computation.md",
        "docs/roll-convention.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "branch": "wi/d1-legacy-vocabulary",
      "evidence": [
        "rg reports no current-API claim that HasTypeDep is the live judgment",
        "single-core documentation remains authoritative",
        "nix develop -c lake build unchanged"
      ],
      "commit": "Label legacy typing vocabulary"
    },
    {
      "id": "H1",
      "title": "Observation localization for supercompilation",
      "outcome": "For a transformation graph with reduction R and supercompilation S, if R ⊆ S and every S edge lies in EqvGen R, then EqvGen S = EqvGen R, and every observation invariant on R factors through both quotients; the statement is explicitly the π0/observable-quotient layer, not a full HoTT model.",
      "dependsOn": [],
      "ownedPaths": [
        "Transport/SCLocalization.lean",
        "docs/sc-localization.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/h1-sc-localization",
      "evidence": [
        "kernel-checked EqvGen inclusion/equality theorem",
        "observation factorization through both quotients",
        "explicit boundary: no full HoTT/∞-groupoid claim",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Localize supercompilation observations"
    },
    {
      "id": "R1",
      "title": "Recursive residual-program calling protocol",
      "outcome": "A residual-program protocol with named definitions, calls with arguments, return, and folding as a recursive call to an ancestor; a step/observation semantics with an explicit guardedness or decrease condition, a certificate that a call unfolds to its body, and a concrete instance built on the existing reverse worker.",
      "dependsOn": [],
      "ownedPaths": [
        "Transport/ResidualProtocol.lean",
        "docs/residual-protocol.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/r1-residual-protocol",
      "evidence": [
        "kernel-checked residual program/call/fold data",
        "call/return or unfolding semantics",
        "guardedness or decrease condition and certificate",
        "concrete recursive reverse instance",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Add a recursive residual-program protocol"
    },
    {
      "id": "H2",
      "title": "1-transformers and certificate calculus",
      "outcome": "A kernel-checked 2-category presentation with 1-transformers (drive, generalise, fold, compute), 2-cell certificates against reduction paths, vertical/horizontal composition, identities, and the coherence obligations stated as explicit fields or laws; no higher supercompilation and no full HoTT model.",
      "dependsOn": [],
      "ownedPaths": [
        "Transport/SCTransform.lean",
        "docs/sc-transformers.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/h2-sc-transform",
      "evidence": [
        "kernel-checked 1-transformer kinds and source/target data",
        "certificate 2-cells and vertical/horizontal composition",
        "coherence obligations as explicit laws or fields",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Establish the 1-transformer certificate calculus"
    },
    {
      "id": "H3",
      "title": "Concrete 0-, 1-, and 2-level supercompilation examples",
      "outcome": "Concrete examples on real outputs: a 0-level residual/output configuration, a 1-level transformer with its certificate, and a 2-level coherence cell between two transformer derivations, each kernel-checked and non-vacuous.",
      "dependsOn": [
        "H2",
        "R1"
      ],
      "ownedPaths": [
        "Transport/SCExamples.lean",
        "docs/sc-examples.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "branch": "wi/h3-sc-examples",
      "evidence": [
        "0-level concrete output instance",
        "1-level transformer and certificate instance",
        "2-level coherence cell instance",
        "non-vacuity checks for all three",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Add 0-, 1-, and 2-level supercompilation examples"
    },
    {
      "id": "H4",
      "title": "2-groupoid localization",
      "outcome": "A 2-groupoid presentation of reduction and supercompilation transformations, with certificates inverted, and a kernel-checked localization statement at the pi1 level; explicitly not the full infinity-groupoid model.",
      "dependsOn": [
        "H2",
        "H3",
        "R1"
      ],
      "ownedPaths": [
        "Transport/SCLocalization2.lean",
        "docs/sc-localization2.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/h4-sc-localization2",
      "evidence": [
        "2-groupoid presentation and certificate inversion",
        "kernel-checked localization/equivalence at pi1",
        "pi0 boundary retained",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Localize the supercompilation 2-groupoid"
    },
    {
      "id": "H5",
      "title": "CwF and groupoid semantics",
      "outcome": "A CwF/groupoid semantics for the certificate calculus, with identity, transport, interpretation, and soundness; a 1-truncated model, with the full infinity-groupoid/Cubical model explicitly out of scope.",
      "dependsOn": [
        "H2",
        "H4",
        "R1"
      ],
      "ownedPaths": [
        "Transport/SCModel.lean",
        "docs/sc-model.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/h5-sc-model",
      "evidence": [
        "CwF/groupoid model data and interpretation",
        "identity and transport soundness",
        "explicit 1-truncation boundary",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Model the certificate calculus in a CwF"
    },
    {
      "id": "H6",
      "title": "2-transformers and higher supercompilation",
      "outcome": "2-transformers as transformations of derivations/strategies, 3-cell coherence, and a concrete higher-supercompilation example, with the relationship to ordinary fold/generalise coherence made explicit.",
      "dependsOn": [
        "H2",
        "H3",
        "H4",
        "R1"
      ],
      "ownedPaths": [
        "Transport/SCTransform2.lean",
        "docs/sc-transformers2.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/h6-sc-transform2",
      "evidence": [
        "2-transformer data and 3-cell coherence",
        "concrete higher-supercompilation example",
        "ordinary fold/generalise coherence compatibility",
        "nix develop -c lake build succeeds with no sorry or axiom"
      ],
      "commit": "Add 2-transformers and higher supercompilation"
    }
  ]
}
```
