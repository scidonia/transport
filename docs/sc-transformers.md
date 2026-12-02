# 1-transformers and the certificate 2-category

A 1-transformer rewrites one supercompilation graph step by step, and the
record that it does so is a *reduction path* in the target graph rather than a
proposition asserting that two configurations agree. `Transport.SCTransform`
packages that reading as a 2-category: configuration graphs are the 0-cells,
graph morphisms with a path lift are the 1-cells, and natural families of
reduction paths are the 2-cells. The four primitive transformer kinds
`drive`, `generalise`, `fold`, and `compute` are presentation data on that
structure, and the coherence obligations of the two 2-cell compositions are
explicit equalities of 2-cell data.

This module is the 0/1/2-level certificate layer only. It does not construct
3-cells or 2-transformers, a supercompiler loop, or a HoTT/∞-groupoid model; the
higher layer is [sc-transformers2.md](sc-transformers2.md) and the
residual-program calling protocol is
[residual-protocol.md](residual-protocol.md). The `Path` inductive is a
`Type`-valued walk, not an identity type, a groupoid, or a π₁ quotient. Concrete
instances on real program outputs are outside this module; the
[sc-examples.md](sc-examples.md) page is a separate layer above it, and the π1
localization page [sc-localization2.md](sc-localization2.md) treats
`Path`-adjacent certificate paths without reinterpreting `Path` here.

## Statement

### 0-cells: configuration graphs

The 0-cells are graphs, not bare carrier types: a certificate is a reduction
path, and a path needs an edge relation.

```lean
structure Graph where
  Conf : Type u
  Red : Conf → Conf → Prop
```

`Graph.Red` is a one-step reduction relation and is not assumed reflexive,
transitive, or well-founded.

### 1-cells: transformers

A 1-cell `Transformer G H` is a graph morphism retaining an image function on
configurations and a lift of reduction paths, with the two functor laws.

```lean
structure Transformer (G H : Graph.{u}) where
  run : G.Conf → H.Conf
  mapPath : {a b : G.Conf} → Path G.Red a b → Path H.Red (run a) (run b)
  mapPath_nil : ∀ a : G.Conf, mapPath (Path.nil a) = Path.nil (run a)
  mapPath_append : ∀ {a b c : G.Conf} (p : Path G.Red a b) (q : Path G.Red b c),
    mapPath (Path.append p q) = Path.append (mapPath p) (mapPath q)
```

The two graph indices are the 1-cell's source and target data:

```lean
def Transformer.source {G H : Graph.{u}} (_ : Transformer G H) : Graph.{u} := G

def Transformer.target {G H : Graph.{u}} (_ : Transformer G H) : Graph.{u} := H
```

The certificate assigned to a single source step is the image of the one-step
path through that step:

```lean
def Transformer.cert {G H : Graph.{u}} (F : Transformer G H)
    {a b : G.Conf} (e : G.Red a b) : Path H.Red (F.run a) (F.run b) :=
  F.mapPath (Path.cons e (Path.nil b))
```

Identity and composition are the graph-morphism identity and composition, with
`mapPath` lifted by identity and by composition respectively:

```lean
def Transformer.id (G : Graph.{u}) : Transformer G G where
  run := fun a => a
  mapPath := fun p => p
  mapPath_nil := fun _ => rfl
  mapPath_append := fun _ _ => rfl

def Transformer.comp {G H K : Graph.{u}} (L : Transformer H K) (F : Transformer G H) :
    Transformer G K where
  run := fun a => L.run (F.run a)
  mapPath := fun p => L.mapPath (F.mapPath p)
  mapPath_nil := fun a => by simp [F.mapPath_nil, L.mapPath_nil]
  mapPath_append := fun p q => by simp [F.mapPath_append, L.mapPath_append]
```

The three 1-cell laws hold definitionally, each by `rfl`:

```lean
theorem Transformer.comp_assoc {G₁ G₂ G₃ G₄ : Graph.{u}}
    (M : Transformer G₃ G₄) (N : Transformer G₂ G₃) (F : Transformer G₁ G₂) :
    Transformer.comp (Transformer.comp M N) F = Transformer.comp M (Transformer.comp N F) := by
  rfl

theorem Transformer.comp_id_left {G H : Graph.{u}} (F : Transformer G H) :
    Transformer.comp (Transformer.id H) F = F := by
  rfl

theorem Transformer.comp_id_right {G H : Graph.{u}} (F : Transformer G H) :
    Transformer.comp F (Transformer.id G) = F := by
  rfl
```

Here `F` and `L` in `Transformer.comp L F` are the source and target legs:
`F : Transformer G H` is applied first, then `L : Transformer H K`.

### The four kinds on presentations

The primitive kinds are an enumeration of tags:

```lean
inductive Kind where
  | drive
  | generalise
  | fold
  | compute
  deriving DecidableEq, Repr
```

A presentation pairs a kind with the 1-cell it presents; the graphs remain the
presentation's indices:

```lean
structure KindedTransformer (G H : Graph.{u}) where
  kind : Kind
  morph : Transformer G H
```

The kind sits on the presentation and not on `Transformer` so that 1-cell
composition stays strictly unital. If `kind` were a field of `Transformer`, then
`Transformer.id G` and `Transformer.comp L F` would have to carry structural
tags; `comp (id G) F` would differ from `F` at the tag, and the identity laws
above would fail. With the kind kept outside the 1-cell, `run` and
`mapPath` of composites are definitionally the composites, which is what makes
those laws `rfl`. A `KindedTransformer G H` still exposes the source and target
graphs through `morph`, via `Transformer.source` and `Transformer.target`.

### 2-cells: certificates against reduction paths

A reduction path is a `Type`-valued inductive family recording its endpoints
and intermediate configurations:

```lean
inductive Path {α : Type u} (Red : α → α → Prop) : α → α → Type u where
  | nil (a : α) : Path Red a a
  | cons {a b c : α} (e : Red a b) (p : Path Red b c) : Path Red a c
```

Concatenation recurses on its first argument, and the computable length counts
steps:

```lean
namespace Path

def append {α : Type u} {Red : α → α → Prop} {a b c : α} :
    Path Red a b → Path Red b c → Path Red a c
  | .nil _, q => q
  | .cons e p, q => .cons e (append p q)

def length {α : Type u} {Red : α → α → Prop} {a b : α} : Path Red a b → Nat
  | .nil _ => 0
  | .cons _ p => length p + 1

end Path
```

A 2-cell between parallel 1-cells is a family of target reduction paths together
with a naturality square for every source step:

```lean
structure Cell {C D : Graph.{u}} (F G : Transformer C D) where
  path : (a : C.Conf) → Path D.Red (F.run a) (G.run a)
  natural : ∀ {a b : C.Conf} (e : C.Red a b),
    Path.append (path a) (G.cert e) = Path.append (F.cert e) (path b)
```

`Cell` is `Type`-valued data, not a proposition: two cells with the same
endpoints can differ in their path components. The naturality field is
propositional, but the path family is not.

Vertical composition concatenates the certificate paths in order, and the
identity 2-cell is the empty path at every configuration:

```lean
def Cell.vcomp {C D : Graph.{u}} {F G H : Transformer C D}
    (γ : Cell G H) (β : Cell F G) : Cell F H where
  path := fun a => Path.append (β.path a) (γ.path a)
  natural := by
    intro a b e
    rw [Path.append_assoc, γ.natural e, ← Path.append_assoc, β.natural e, Path.append_assoc]

def Cell.id {C D : Graph.{u}} (F : Transformer C D) : Cell F F where
  path := fun a => Path.nil (F.run a)
  natural := by
    intro a b e
    simp [Path.append_nil]
```

Horizontal composition whiskers the inner cell's path by the outer 1-cell's
`mapPath`, then concatenates it with the outer cell's path:

```lean
def Cell.hcomp {C D E : Graph.{u}} {F F' : Transformer C D} {L L' : Transformer D E}
    (β : Cell L L') (α : Cell F F') : Cell (L.comp F) (L'.comp F')
```

Its `path` component is
`fun a => Path.append (β.path (F.run a)) (L'.mapPath (α.path a))`. The
naturality field is proved from naturality of `β` at the path of `α`, the two
`mapPath_append` laws, and path associativity.

The naturality square of `Cell` is stated at a single source step. It extends to
an arbitrary reduction path by induction on that path:

```lean
theorem Cell.naturalPath {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) :
    ∀ {a b : C.Conf} (p : Path C.Red a b),
      Path.append (β.path a) (G.mapPath p) = Path.append (F.mapPath p) (β.path b)
```

`Cell.naturalPath` is the load-bearing technical lemma for horizontal
composition and interchange: the step-naturality field is the base case, and
`mapPath_append` turns the inductive step into a reassociation.

### Coherence laws

The associativity and unit laws of the two 2-cell compositions are bundled as
six explicit fields:

```lean
structure Coherent where
  vcomp_assoc : ∀ {C D : Graph.{u}} {F G H K : Transformer C D}
    (δ : Cell H K) (γ : Cell G H) (β : Cell F G),
    Cell.vcomp δ (Cell.vcomp γ β) = Cell.vcomp (Cell.vcomp δ γ) β
  vcomp_id_left : ∀ {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G),
    Cell.vcomp (Cell.id G) β = β
  vcomp_id_right : ∀ {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G),
    Cell.vcomp β (Cell.id F) = β
  hcomp_assoc : ∀ {A B C D : Graph.{u}} {F F' : Transformer A B}
    {L L' : Transformer B C} {M M' : Transformer C D}
    (κ : Cell M M') (β : Cell L L') (α : Cell F F'),
    Cell.hcomp κ (Cell.hcomp β α) = Cell.hcomp (Cell.hcomp κ β) α
  hcomp_id_left : ∀ {C D : Graph.{u}} {F F' : Transformer C D} (α : Cell F F'),
    Cell.hcomp (Cell.id (Transformer.id D)) α = α
  hcomp_id_right : ∀ {C D : Graph.{u}} {F F' : Transformer C D} (β : Cell F F'),
    Cell.hcomp β (Cell.id (Transformer.id C)) = β
```

Each field is discharged by the matching theorem, and `coherent : Coherent`
collects the six:

```lean
theorem coherent : Coherent where
  vcomp_assoc := Cell.vcomp_assoc
  vcomp_id_left := Cell.vcomp_id_left
  vcomp_id_right := Cell.vcomp_id_right
  hcomp_assoc := Cell.hcomp_assoc
  hcomp_id_left := Cell.hcomp_id_left
  hcomp_id_right := Cell.hcomp_id_right
```

The interchange law is not a field of `Coherent`; it is stated and proved
separately:

```lean
theorem Cell.interchange {C D E : Graph.{u}}
    {F₀ F₁ F₂ : Transformer C D} {L₀ L₁ L₂ : Transformer D E}
    (β' : Cell L₁ L₂) (β : Cell L₀ L₁) (α' : Cell F₁ F₂) (α : Cell F₀ F₁) :
    Cell.vcomp (Cell.hcomp β' α') (Cell.hcomp β α) = Cell.hcomp (Cell.vcomp β' β) (Cell.vcomp α' α)
```

The proof content of each law is a short chain of path facts:

| Law | Proof content |
| --- | --- |
| `Cell.vcomp_assoc` | `Cell.ext'` and `Path.append_assoc` |
| `Cell.vcomp_id_left` | `Cell.ext'` then `Path.append_nil`, by induction on the path |
| `Cell.vcomp_id_right` | `Cell.ext'` then `rfl`; the empty path on the left is `Path.append`'s nil case |
| `Cell.hcomp_assoc` | `Cell.ext'`, `M'.mapPath_append`, and `Path.append_assoc` |
| `Cell.hcomp_id_left` | `Cell.ext'` then `rfl`; the empty outer path is absorbed definitionally |
| `Cell.hcomp_id_right` | `Cell.ext'`, `F'.mapPath_nil`, and `Path.append_nil` |
| `Cell.interchange` | `Cell.ext'`, `Cell.naturalPath β'` at the path of `α`, and `Path.append_assoc` |

These are equalities of `Cell` values, which are `Type`-valued 2-cell data, and
they are not discharged by proof irrelevance. `Cell.ext'` is a proof-only helper
that reduces a cell equality to pointwise equality of the `path` families; it
uses proof irrelevance only for the `natural` fields, while the path components
must still be rewritten by the path laws above. The witness separates two cells
with the same endpoints (`Witness.cellOne_ne_cellTwo`), so `Cell` is not a
subsingleton and no law is vacuous for that reason.

## Witness

The witness is one graph `Witness.W` on three configurations, with a directed
cycle and a self-loop at each:

```lean
inductive Node where
  | n0
  | n1
  | n2
  deriving DecidableEq, Repr

def WRed : Node → Node → Prop
  | .n0, .n0 => True
  | .n0, .n1 => True
  | .n1, .n1 => True
  | .n1, .n2 => True
  | .n2, .n2 => True
  | .n2, .n0 => True
  | _, _ => False

def W : Graph where
  Conf := Node
  Red := WRed
```

There is one presentation per kind. `driveT` is the identity 1-cell;
`generaliseT`, `foldT`, and `computeT` are the constant graph morphisms at
`n1`, `n2`, and `n0`, whose `mapPath` collapses every path to the empty path at
the constant value.

Three named paths provide the 2-cell data:

- `p₁ : Path W.Red Node.n1 Node.n2`, the direct step, length 1;
- `p₂ : Path W.Red Node.n1 Node.n2`, the same endpoints through the self-loop at
  `n2`, length 2;
- `pBack : Path W.Red Node.n2 Node.n1`, through `n0`, length 2.

The lengths are kernel-checked as `p₁_length`, `p₂_length`, and
`pBack_length`. The two parallel paths `p₁` and `p₂` are what make distinct
2-cells with the same endpoints possible.

The witness 2-cells are `cellOne` and `cellTwo`, both
`Cell generaliseT.morph foldT.morph`, with path components `p₁` and `p₂`, and
`cellBack : Cell foldT.morph generaliseT.morph` with component `pBack`. Their
naturality squares hold because the constant morphisms assign the empty path to
every step, so each square reduces to a path unit law and is discharged by
`Path.append_nil`.

Both composites are non-vacuous:

```lean
def vertComp : Cell generaliseT.morph generaliseT.morph :=
  Cell.vcomp cellBack cellOne

theorem vertComp_length : (vertComp.path Node.n0).length = 3

theorem vertComp_ne_nil : vertComp.path Node.n0 ≠ Path.nil (Node.n1)

def horizComp :
    Cell (generaliseT.morph.comp driveT.morph) (foldT.morph.comp driveT.morph) :=
  Cell.hcomp cellTwo (Cell.id driveT.morph)

theorem horizComp_length : (horizComp.path Node.n0).length = 2

theorem horizComp_nonempty : (horizComp.path Node.n0).length ≠ 0
```

`vertComp` concatenates a one-step and a two-step path and has length 3, so it
is not the identity 2-cell. `horizComp` horizontally composes `cellTwo` with the
identity 2-cell on `driveT.morph` and has length 2; its endpoints are the
distinct composite 1-cells
`generaliseT.morph.comp driveT.morph` and `foldT.morph.comp driveT.morph`. The
path of `horizComp` runs from `n1` to `n2`, so no `Path.nil` statement is
available for it; non-emptiness is stated by the length measure.

The checked kind and 1-cell separations are these four:

```lean
theorem kinds_distinct : Kind.drive ≠ Kind.fold
theorem drive_ne_fold : driveT ≠ foldT
theorem generalise_morph_ne_fold_morph : generaliseT.morph ≠ foldT.morph
theorem comp_runs_differ :
    (generaliseT.morph.comp driveT.morph).run Node.n0 ≠
      (foldT.morph.comp driveT.morph).run Node.n0
```

`kinds_distinct` separates the tags; `drive_ne_fold` separates two presentations
by their `kind` field; `generalise_morph_ne_fold_morph` separates the underlying
1-cells by `run` (`n1` against `n2`); and `comp_runs_differ` separates two
composite 1-cells by `run` at `n0`. Pairwise distinctness of the four
presentations is not claimed. Separately, `cellOne_ne_cellTwo` shows the 2-cell
type is not a subsingleton.

## Build and trust

The module is checked in the repository toolchain with

```bash
nix develop -c lake build Transport.SCTransform
```

which exits 0 and emits no diagnostics. The root module `Transport.lean` imports
`Transport.SCTransform`, so a bare `lake build` covers this file; the per-module
target above remains the direct check of this page's declarations.

A `#print axioms` census over the 28 source-written theorems was run from a
scratch file outside the repository that imports the module. Every footprint is
a subset of `{propext, Quot.sound}`, and there is no `sorryAx` and no
`Classical.choice` anywhere in the census. Observed upper bounds, grouped:

- axiom-free: `Path.nil_append`, `Path.append_nil`, `Path.append_assoc`,
  `Cell.naturalPath`, `Witness.kinds_distinct`;
- `{Quot.sound}`: `Cell.ext'`;
- `{propext}`: `Transformer.comp_assoc`, `Transformer.comp_id_left`,
  `Transformer.comp_id_right`, the five computed witness lengths,
  `Witness.vertComp_ne_nil`, `Witness.horizComp_nonempty`,
  `Witness.cellOne_ne_cellTwo`, `Witness.drive_ne_fold`,
  `Witness.generalise_morph_ne_fold_morph`, `Witness.comp_runs_differ`;
- `{propext, Quot.sound}`: the seven 2-cell law theorems
  (`Cell.vcomp_assoc`, `Cell.vcomp_id_left`, `Cell.vcomp_id_right`,
  `Cell.hcomp_assoc`, `Cell.hcomp_id_left`, `Cell.hcomp_id_right`,
  `Cell.interchange`) and `coherent`.

These are upper bounds rather than exact proof-term footprints: for declarations
whose types mention `Witness.WRed` or `Witness.W`, the printed footprint is
collected through the declaration's type and constant closure, so `propext` can
appear from the propositions in the graph's type even when no propositional
extensionality step occurs in the proof.

The 0-level quotient layer is [sc-localization.md](sc-localization.md); the
formalization map is [formalization.md](formalization.md); the surrounding
development is [supercompilation-and-transport.md](supercompilation-and-transport.md).
