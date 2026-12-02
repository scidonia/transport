# 2-transformers, 3-cells, and higher-supercompilation coherence

`Transport/SCTransform2.lean` adds a strict higher layer above the certificate
2-category of [sc-transformers.md](sc-transformers.md). The hom-category of a
pair of graphs `C` and `D` has the 1-cells `Transformer C D` as objects and the
2-cells `Cell F F'` as morphisms. On that category a *2-transformer* is a
strict endofunctor, and a *3-cell* is a modification between two such
endofunctors. Identity, composition, associativity, and unit laws are supplied
at both levels, and the construction is then instantiated twice: once on a real
residual run and once on the ordinary generalise/fold witness of the 2-cell
page.

The concrete instance is the real reverse run presented in
[sc-examples.md](sc-examples.md). The three-edge suffix of that run is a 2-cell
from the identity transformer to the constant output transformer, and
precomposition with an endomorphism turns it into 3-cells at the strategy and
drive hom-categories. The word of that suffix is definitionally H4's long word,
and its π₁ class is the class of the shortcut word
([sc-localization2.md](sc-localization2.md)); the two words are distinct, so
the class equality is a quotient identification rather than a syntactic
coincidence. The ordinary generalise/fold witness of the 2-cell page is the
same construction on a three-node witness graph.

The module imports `Transport.SCTransform`, `Transport.SCExamples`, and
`Transport.SCLocalization2`, and lives in the namespace
`Transport.SCTransform2`. Every declaration below is checked by the kernel.
This is a strict endofunctor and modification layer on one hom-category: it is
not a 2-functor between the full 2-categories, it contains no weak or pseudo
data, and it is not a general supercompiler. `Path` remains a forward-only
walk, and no functor from the transformer 2-category into `Pi1P` is claimed.

## Statement

### The hom-category of 1-cells and 2-cells

The objects of the hom-category are the 1-cells `Transformer C D`
(`Transport/SCTransform.lean:91-97`) and its morphisms are the 2-cells
`Cell F F'` (`Transport/SCTransform.lean:147-151`), families of reduction paths
natural with respect to the images of source steps. Vertical composition is
path concatenation and the identity cell is the empty path at every
configuration (`Transport/SCTransform.lean:167-181`). The three vertical laws
`Cell.vcomp_assoc`, `Cell.vcomp_id_left`, and `Cell.vcomp_id_right`
(`Transport/SCTransform.lean:235-252`) make it an ordinary category, and this
is the structure a 2-transformer is an endofunctor of.

Horizontal composition `Cell.hcomp`
(`Transport/SCTransform.lean:199-233`) belongs to the ambient 2-category. This
module uses it only to whisker a 2-cell by an identity 2-cell, in the two forms
`Cell.hcomp β (Cell.id S)` and `Cell.hcomp (Cell.id F) α`; it never composes
two non-identity higher cells, and it defines no horizontal composition of
2-transformers.

### 2-transformers: strict endofunctors of the hom-category

A 2-transformer is a strict endofunctor of `Transformer C D`: an object map on
1-cells, a morphism map on 2-cells, and the two endofunctor laws as equalities
of 2-cell data.

```lean
structure TwoTransformer {C D : Graph.{u}} where
  obj : Transformer C D → Transformer C D
  cell : {F F' : Transformer C D} → Cell F F' → Cell (obj F) (obj F')
  cell_id : ∀ (F : Transformer C D), cell (Cell.id F) = Cell.id (obj F)
  cell_vcomp : ∀ {F F' F'' : Transformer C D} (γ : Cell F' F'') (β : Cell F F'),
    cell (Cell.vcomp γ β) = Cell.vcomp (cell γ) (cell β)
```

The structure is `Transport/SCTransform2.lean:39-44`, and these four fields are
its whole structure. `cell_id` and `cell_vcomp` are equalities of `Cell` values,
not propositional assertions about them, so the laws are strict. Nothing in the
structure mentions the carriers of `C` or `D` except through `Transformer C D`:
a 2-transformer acts on 1-cells and 2-cells and has no separate action on
0-cells.

### Identity, composition, and the laws

The identity 2-transformer is the identity endofunctor, and composition is
endofunctor composition (`Transport/SCTransform2.lean:50-64`).

```lean
def id : TwoTransformer (C := C) (D := D) where
  obj := fun F => F
  cell := fun β => β
  cell_id := fun _ => rfl
  cell_vcomp := fun _ _ => rfl

def comp (Ψ Φ : TwoTransformer (C := C) (D := D)) : TwoTransformer (C := C) (D := D) where
  obj := fun F => Ψ.obj (Φ.obj F)
  cell := fun β => Ψ.cell (Φ.cell β)
  cell_id := by
    intro F
    rw [Φ.cell_id, Ψ.cell_id]
  cell_vcomp := by
    intro F F' F'' γ β
    rw [Φ.cell_vcomp, Ψ.cell_vcomp]
```

The three laws hold definitionally at the level of the structure
(`Transport/SCTransform2.lean:66-73`):

```lean
theorem comp_assoc (M N F : TwoTransformer (C := C) (D := D)) :
    comp (comp M N) F = comp M (comp N F) := rfl

theorem comp_id_left (F : TwoTransformer (C := C) (D := D)) :
    comp id F = F := rfl

theorem comp_id_right (F : TwoTransformer (C := C) (D := D)) :
    comp F id = F := rfl
```

Both unit laws and associativity are `rfl`: structure equality reduces to
fieldwise equality, and each field of the two sides is the same function.
`comp`'s own two field proofs are the corresponding rewrites by the components'
laws, so no path algebra is needed at this level.

### Whiskering by an endomorphism

For an endomorphism `S : Transformer C C`, precomposition is a 2-transformer of
`Transformer C D` (`Transport/SCTransform2.lean:75-93`). The source object must
be an endomorphism, because `obj F = F.comp S` has to remain a 1-cell from `C`
to `D`.

```lean
def precomp (S : Transformer C C) : TwoTransformer (C := C) (D := D) where
  obj := fun F => F.comp S
  cell := fun {F F'} β => Cell.hcomp β (Cell.id S)
  cell_id := by
    intro F
    apply Cell.ext'
    intro a
    simp [Cell.hcomp, Cell.id, Transformer.comp, F.mapPath_nil]
  cell_vcomp := by
    intro F F' F'' γ β
    apply Cell.ext'
    intro a
    show Path.append (Path.append (β.path (S.run a)) (γ.path (S.run a)))
        (F''.mapPath (Path.nil (S.run a))) =
      Path.append (Path.append (β.path (S.run a)) (F'.mapPath (Path.nil (S.run a))))
        (Path.append (γ.path (S.run a)) (F''.mapPath (Path.nil (S.run a))))
    rw [F'.mapPath_nil, F''.mapPath_nil]
    simp [Path.append_nil]
```

The cell map sends `β : Cell F F'` to the whisker
`Cell.hcomp β (Cell.id S)`, whose path at a source configuration `a` is

```text
Path.append (β.path (S.run a)) (F'.mapPath (Path.nil (S.run a)))
```

and whose endpoints are `F.comp S` and `F'.comp S`. The `cell_id` field
reduces, after `Cell.ext'`, to the empty path at `F.run (S.run a)`, and
`F.mapPath_nil` collapses the image of the empty source path, so the whisker of
the identity cell is the identity cell of the composite. The `cell_vcomp` field
is path algebra: after the explicit `show`, the two sides differ only in the
positions of the empty paths `F'.mapPath (Path.nil …)` and
`F''.mapPath (Path.nil …)`; the two `mapPath_nil` rewrites remove them and
`Path.append_nil` closes the goal. No naturality argument is re-proved, because
both fields are path equations between cells with the same endpoints.

### 3-cells: modifications

A 3-cell between two 2-transformers is a modification: one component 2-cell per
1-cell, natural against the two 2-transformer cell maps
(`Transport/SCTransform2.lean:96-99`).

```lean
structure ThreeCell {C D : Graph.{u}} (Φ Ψ : TwoTransformer (C := C) (D := D)) where
  component : (F : Transformer C D) → Cell (Φ.obj F) (Ψ.obj F)
  natural : ∀ {F F' : Transformer C D} (β : Cell F F'),
    Cell.vcomp (component F') (Φ.cell β) = Cell.vcomp (Ψ.cell β) (component F)
```

The `natural` field is one square per 2-cell `β : Cell F F'`. Its left side
applies `Φ` to `β` and then the component at `F'`; its right side applies the
component at `F` and then `Ψ` to `β`. The two composites are 2-cells
`Cell (Φ.obj F) (Ψ.obj F')`.

Extensionality is pointwise. Since the `natural` field is an equality, hence a
proposition, two 3-cells with the same components are equal:

```lean
theorem ext {α β : ThreeCell Φ Ψ} (h : ∀ F, α.component F = β.component F) : α = β
```

The proof cases on both structures, applies `funext` to the component
families, and then closes by `rfl`; the naturality proofs are not compared.

### 3-cell identity and vertical composition

Identity and vertical composition are componentwise, using the corresponding
2-cell operations:

```lean
def id (Φ : TwoTransformer (C := C) (D := D)) : ThreeCell Φ Φ where
  component := fun F => Cell.id (Φ.obj F)
  natural := by
    intro F F' β
    rw [Cell.vcomp_id_left, Cell.vcomp_id_right]

def vcomp (Θ : ThreeCell Ψ Χ) (Ξ : ThreeCell Φ Ψ) : ThreeCell Φ Χ where
  component := fun F => Cell.vcomp (Θ.component F) (Ξ.component F)
  natural := by
    intro F F' β
    rw [← Cell.vcomp_assoc, Ξ.natural β, Cell.vcomp_assoc, Θ.natural β, ← Cell.vcomp_assoc]
```

The associativity and unit laws are proved with `ThreeCell.ext` and the matching
2-cell law, so they inherit H2's vertical coherence at every component:

```lean
theorem vcomp_assoc {Ω : TwoTransformer (C := C) (D := D)}
    (Τ : ThreeCell Χ Ω) (Θ : ThreeCell Ψ Χ) (Ξ : ThreeCell Φ Ψ) :
    vcomp (vcomp Τ Θ) Ξ = vcomp Τ (vcomp Θ Ξ)

theorem vcomp_id_left (Ξ : ThreeCell Φ Ψ) : vcomp (id Ψ) Ξ = Ξ

theorem vcomp_id_right (Ξ : ThreeCell Φ Ψ) : vcomp Ξ (id Φ) = Ξ
```

The naturality field of `vcomp` is a five-step rewrite: `← Cell.vcomp_assoc`
reassociates the left composite, `Ξ.natural β` replaces the inner square,
`Cell.vcomp_assoc` reassociates, `Θ.natural β` replaces the outer square, and
`← Cell.vcomp_assoc` returns to the required grouping.

### `precompCell` and its functoriality

A 2-cell `α : Cell S S'` between endomorphisms induces a 3-cell between the two
whiskering 2-transformers, with the identity cell on the outer 1-cell as the
other whisker (`Transport/SCTransform2.lean:143-152`):

```lean
def precompCell {S S' : Transformer C C} (α : Cell S S') :
    ThreeCell (TwoTransformer.precomp (C := C) (D := D) S)
      (TwoTransformer.precomp (C := C) (D := D) S') where
  component := fun F => Cell.hcomp (Cell.id F) α
  natural := by
    intro F F' β
    show Cell.vcomp (Cell.hcomp (Cell.id F') α) (Cell.hcomp β (Cell.id S)) =
      Cell.vcomp (Cell.hcomp β (Cell.id S')) (Cell.hcomp (Cell.id F) α)
    rw [Cell.interchange, Cell.interchange, Cell.vcomp_id_right, Cell.vcomp_id_left,
      Cell.vcomp_id_left, Cell.vcomp_id_right]
```

The component at `F` has path
`Path.append (Path.nil (F.run (S.run a))) (F.mapPath (α.path a))`, which is the
image under `F` of the path of `α`. The naturality square is exactly
`Cell.interchange` applied twice — once to move `α` past `β` on each side —
together with the four vertical unit laws that discard the identity whiskers.

The assignment is functorial in `α`:

```lean
theorem precompCell_id (S : Transformer C C) :
    precompCell (C := C) (D := D) (Cell.id S) =
      id (TwoTransformer.precomp (C := C) (D := D) S)

theorem precompCell_vcomp {S S' S'' : Transformer C C}
    (γ : Cell S' S'') (β : Cell S S') :
    precompCell (C := C) (D := D) (Cell.vcomp γ β) =
      vcomp (precompCell (C := C) (D := D) γ)
        (precompCell (C := C) (D := D) β)
```

`precompCell_id` is proved by extensionality at each `F` and the `cell_id`
field of `precomp S`; `precompCell_vcomp` is proved by extensionality, then
`Cell.ext'`, then the explicit `change` of the two append chains, one
`F.mapPath_append` rewrite, and `rfl`.

These two theorems are precisely the functor laws for the assignment

```text
S  ↦  TwoTransformer.precomp S
α  ↦  ThreeCell.precompCell α
```

from the endomorphism category of `Transformer C C` — objects the
endomorphisms, morphisms the cells between them, with vertical composition and
identity from H2 — into the category whose objects are the 2-transformers on
`Transformer C D` and whose morphisms are the 3-cells, with `ThreeCell.vcomp`
and `ThreeCell.id`. The identity law is `precompCell_id`, the composition law
is `precompCell_vcomp`, and associativity and the unit laws on the target side
are the 3-cell theorems above. No bundled `Functor` instance is declared, and
no action on the 0-cells of the ambient 2-category is part of this assignment.

### The concrete higher example on the real run

The source graph is H3's presented run: four nodes `n0`, `n1`, `n2`, `n3`, the
three edges `e0`, `e1`, `e2`, and the remaining suffix `runSuffix` from each
node to `n3` (`Transport/SCExamples.lean:188-224`). The constant output
transformer sends every node to the output node and every path to the empty
path there:

```lean
def runToOut : Transformer runGraph runGraph where
  run := fun _ => RunNode.n3
  mapPath := fun _ => Path.nil RunNode.n3
  mapPath_nil := fun _ => rfl
  mapPath_append := fun _ _ => rfl
```

The three-edge suffix is a 2-cell from the identity transformer to `runToOut`
(`Transport/SCTransform2.lean:181-194`):

```lean
def runSuffixCell : Cell (Transformer.id runGraph) runToOut where
  path := runSuffix
  natural := by
    intro i j e
    cases e with
    | e0 => exact congrArg (Path.cons RunRed.e0) (Path.append_nil (runSuffix RunNode.n1))
    | e1 => exact congrArg (Path.cons RunRed.e1) (Path.append_nil (runSuffix RunNode.n2))
    | e2 => exact congrArg (Path.cons RunRed.e2) (Path.append_nil (runSuffix RunNode.n3))
```

Its naturality field has one square per presented edge, and each square is
closed by `Path.append_nil` under `Path.cons` of that edge.

Precomposing that cell at the drive hom-category and at the strategy
hom-category gives the two 3-cells of the example:

```lean
def runDriveCell : ThreeCell
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) (Transformer.id runGraph))
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) runToOut) :=
  ThreeCell.precompCell (C := runGraph) (D := revConfGraph) runSuffixCell

def runStrategyCell : ThreeCell
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) (Transformer.id runGraph))
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) runToOut) :=
  ThreeCell.precompCell (C := runGraph) (D := runGraph) runSuffixCell
```

The two cells are `Transport/SCTransform2.lean:196-212`. `runDriveCell` is the
drive-level 3-cell on the hom-category of `Transformer runGraph revConfGraph`,
and `runStrategyCell` is the strategy-level one on
`Transformer runGraph runGraph`. Their components are
computed by the checking kernel (`Transport/SCTransform2.lean:201-219`):

```lean
theorem runDriveCell_component_length :
    ((runDriveCell.component runDriveT).path RunNode.n0).length = 3

theorem runDriveCell_component_nonempty :
    ((runDriveCell.component runDriveT).path RunNode.n0).length ≠ 0

theorem runStrategyCell_component_id :
    (runStrategyCell.component (Transformer.id runGraph)).path RunNode.n0 =
      runSuffix RunNode.n0

theorem runStrategyCell_component_length :
    ((runStrategyCell.component (Transformer.id runGraph)).path RunNode.n0).length = 3
```

The drive component at the real drive derivation `runDriveT` has the three
drive-image edges of `runSuffix n0`, and is non-empty. The strategy component
at the identity transformer is literally the suffix path `runSuffix n0`, with
length 3, so the 3-cell exposes the real suffix instead of an opaque composite.

The two 2-transformers compared by each 3-cell are distinct as data. At the
strategy hom-category the separation uses the object maps at the identity
transformer and the run at `n0`: one gives `n0`, the other `n3`, and
`RunNode.noConfusion` rules out their equality.

```lean
theorem runStrategyTwoTransformers_ne :
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) (Transformer.id runGraph)) ≠
      (TwoTransformer.precomp (C := runGraph) (D := runGraph) runToOut)

theorem runDriveTwoTransformers_ne :
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) (Transformer.id runGraph)) ≠
      (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) runToOut)
```

The drive separation is the same two-step argument at `runDriveT`: the object
maps send `n0` to `runDriveT.run n0`, a call configuration, and to
`runDriveT.run n3`, an output configuration, and `RevConf.noConfusion`
separates the `.call` and `.out` constructors. Both proofs obtain the
contradiction from the shape of the constructors, not from a list of
assumptions. Both proofs are at `Transport/SCTransform2.lean:221-239`.

### The word of the suffix and its π₁ class

H4's `Zigzag` has forward and backward steps. A forward `Path` over the
presented run relation is sent to a `Zigzag` word over the supercompilation
relation `RunS` by turning each run edge into the matching forward step
(`Transport/SCTransform2.lean:241-255`):

```lean
def pathToWord : {a b : RunNode} → Path RunRed a b → Zigzag RunS a b
  | _, _, .nil _ => Zigzag.nil _
  | _, _, .cons e p => Zigzag.fwd (runS_of e) (pathToWord p)
```

`runS_of` is H4's inclusion of presented run edges into the supercompilation
relation (`Transport/SCLocalization2.lean:690-696`), and `pathToWord` uses no
backward case. The suffix word is H4's long word by definition, and its length
is 3:

```lean
theorem runSuffixWord_eq_long :
    pathToWord (runSuffix RunNode.n0) = runLongWord := rfl

theorem runSuffixWord_length : (pathToWord (runSuffix RunNode.n0)).length = 3 := rfl
```

Its `Pi1P` class is the class of the one-step shortcut word:

```lean
theorem runSuffixWord_pi1 :
    (Quot.mk (HomP runPresentation) (pathToWord (runSuffix RunNode.n0)) :
      Pi1P runPresentation RunNode.n0 RunNode.n3) =
      Quot.mk _ runShortcutWord := by
  rw [runSuffixWord_eq_long]
  exact runShortcut_eq_in_pi1.symm
```

`Pi1P` is the quotient of `Zigzag` by the homotopy relation `HomP`
(`Transport/SCLocalization2.lean:412-413`), and `runShortcut_eq_in_pi1`
(`Transport/SCLocalization2.lean:758-762`) is `Quot.sound` of the certificate
`HomP.cert` at `RunS.shortcut`. The quotient equality is not a collapse of the
word type: `runWords_ne` (`Transport/SCLocalization2.lean:749-753`) proves
`runShortcutWord ≠ runLongWord` by their lengths 1 and 3. The identification of
the two words therefore happens in `Pi1P` and not before the quotient, and
`pathToWord` is a function on forward paths only.

### Ordinary generalise/fold coherence

H2's witness has the identity, generalise, fold, and compute presentations on
the three-node witness graph. The generalise and fold morphisms are constant at
`n1` and `n2`, and `Witness.cellOne` is a 2-cell from the generalise morphism
to the fold morphism with path component `Witness.p₁`, the one-step path from
`n1` to `n2`. The same precomposition construction applies
(`Transport/SCTransform2.lean:259-269`):

```lean
def ordinaryHigherCell : ThreeCell
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.generaliseT.morph)
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.foldT.morph) :=
  ThreeCell.precompCell (C := Witness.W) (D := Witness.W) Witness.cellOne
```

Its component at the identity transformer has the constant path `Witness.p₁`,
and the two 2-transformers are distinct:

```lean
theorem ordinaryHigherCell_component_id :
    (ordinaryHigherCell.component (Transformer.id Witness.W)).path Witness.Node.n0 =
      Witness.p₁ := rfl

theorem ordinaryHigherCell_length :
    ((ordinaryHigherCell.component (Transformer.id Witness.W)).path Witness.Node.n0).length = 1

theorem ordinaryTwoTransformers_ne :
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.generaliseT.morph) ≠
      (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.foldT.morph)
```

The separation again reads the object maps at the identity transformer and the
run at `n0`: generalise gives `n1`, fold gives `n2`, and
`Witness.Node.noConfusion` closes the proof. So ordinary generalise/fold
coherence is an instance of the same higher construction as the run example,
not a separate theory.

## Witness and separation

The higher layer is not vacuous, and the module's own terms show it:

- the drive component at `runDriveT` and the strategy component at the
  identity transformer both have path length 3 at `n0`, so neither 3-cell is
  the identity 3-cell, whose components are empty paths;
- `runStrategyTwoTransformers_ne` and `runDriveTwoTransformers_ne` separate the
  two 2-transformers at each hom-category by `RunNode.noConfusion` and
  `RevConf.noConfusion` respectively;
- on the witness graph, `ordinaryHigherCell` has the one-step path `Witness.p₁`
  at the identity transformer, and `ordinaryTwoTransformers_ne` separates the
  generalise and fold composites by `Witness.Node.noConfusion`;
- `ThreeCell.ext` is genuinely extensional: the `natural` field is a
  proposition, so no coherence data is hidden behind a component equality.

The 2-cell level below is H2's own evidence and is not re-proved here. That
page already separates `Witness.cellOne` from `Witness.cellTwo` by
`Witness.cellOne_ne_cellTwo`, so `Cell` is not a subsingleton and the strict
laws on this page are not vacuous for lack of cells.

## Build and trust

The per-module target is the check that covers this page's declarations:

```bash
nix develop -c lake build Transport.SCTransform2
```

This was observed to exit 0 and report

```text
Build completed successfully (8 jobs).
```

`Transport.lean` imports `Transport.SCTransform2`, so a bare `lake build`
covers this file; the per-module target above remains the direct check of this
page's declarations.

A source scan over `Transport/SCTransform2.lean` finds no `sorry`, no `admit`,
no `native_decide`, no `Classical.choice`, and no `axiom`. A `#print axioms`
census over the module's 35 source-written declarations was run from a scratch
file outside the repository that imports the module. Every footprint is a
subset of `{propext, Quot.sound}`; there is no `sorryAx`, no
`Classical.choice`, and no `Lean.ofReduceBool` in the output. Grouped by
footprint:

- axiom-free: 5 declarations;
- `{propext}`: 7 declarations;
- `{Quot.sound}`: 1 declaration;
- `{propext, Quot.sound}`: 22 declarations.

The counts sum to 35. These are upper bounds rather than exact proof-term
footprints: the printed footprint is collected through a declaration's type and
constant closure, so `propext` can appear from the propositions in a type even
when no propositional extensionality step occurs in the proof. Every reported
footprint is within the repository policy of `propext` and `Quot.sound` only,
as recorded in [formalization.md](formalization.md).

A scratch file outside the repository instantiates the witness terms of the
module's concrete declarations — 45 examples in all — and elaborates against
the built module.

## Boundaries and open work

This is a strict endofunctor layer on one hom-category `Transformer C D`, not a
2-functor between the full 2-categories of graphs, transformers, and cells. A
2-transformer acts on 1-cells and 2-cells only: there is no action on 0-cells,
no horizontal composition of 2-transformers with `Cell.hcomp`, and no bundled
2-functor. The 2-transformer composition, associativity, and unit laws are the
endofunctor laws of one hom-category, and `precomp` is defined only for
endomorphisms because a general `Transformer H C` with `H ≠ C` could not be
precomposed into `Transformer C D`.

3-cells are modifications with one naturality square. There is no 4-cell, no
higher coherence beyond the listed identity, associativity, and unit laws, and
no 3-truncation data. The laws are strict equalities of 2-cell data, not weak
or pseudo functor laws, and this page claims no such weaker structure.

`Path` remains H2's forward-only walk
(`Transport/SCTransform.lean:41-46`); no identity type, transport, univalence,
groupoid model, or ∞-groupoid model is introduced. The π₁ comparison is H4's
existing quotient equality (`Transport/SCLocalization2.lean:758-762`):
`pathToWord` is a function on forward paths, and no functor from the transformer
2-category into `Pi1P` is claimed. The wall recorded in
[sc-localization2.md](sc-localization2.md) — no same-category inverse for
`Cell`, no functor into `Pi1P` — is unchanged by this module.

The concrete example is the four-node presentation `runGraph` of one real
reverse run (`Transport/SCExamples.lean:188-205`), not a general supercompiler,
not a loop, and not a statement about steps outside that run. The witness
instance is H2's three-node graph, so it is the same construction at a second
concrete presentation rather than a general theorem about arbitrary graphs.

The 0/1/2-level certificate layer is described by
[sc-transformers.md](sc-transformers.md), whose development is the
`Transport.SCTransform` module, and the concrete run by
[sc-examples.md](sc-examples.md), whose development is `Transport.SCExamples`.
This page adds a separate module above both: it imports those two modules,
together with the π₁ localization of [sc-localization2.md](sc-localization2.md),
and none of those modules imports `Transport.SCTransform2`. The formalization
map is [formalization.md](formalization.md).
