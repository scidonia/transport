# Transport metatheory roadmap

This roadmap covers the next metatheory layer after the single typing core and
full-core progress. Items are independent only where the dependency graph says
so; `C2` consumes the conversion judgment from `C1`, and `C3` consumes both.
`D1` is an independent documentation/API-vocabulary item.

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

## Items

| id | outcome | depends on |
| --- | --- | --- |
| C1 | A sound typed-conversion judgment resolves or explicitly bounds the conversion-aware application obstruction. | — |
| C2 | A derivational `StepDepTyped` has beta/iota/appFun/appArg/caseScrut constructors and subject reduction from source typing. | C1 |
| C3 | Index-changing `caseScrut` is typed under an explicit typed-context or index-conversion premise. | C1, C2 |
| D1 | Current docs and API vocabulary no longer present removed `HasTypeDep` names as current. | — |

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
      "dependsOn": ["C1"],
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
      "dependsOn": ["C1", "C2"],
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
    }
  ]
}
```
