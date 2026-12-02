import Transport.SCTransform
import Transport.SCExamples
import Transport.SCLocalization2

/-!
# 2-transformers, 3-cells, and higher-supercompilation coherence

`Transport.SCTransform` carries the 0/1/2 level: graphs, transformers, and
certificate cells. This module adds the strict higher layer on one hom-category
`Transformer C D`.

A 2-transformer is a strict endofunctor of that hom-category: it maps 1-cells
to 1-cells and 2-cells to 2-cells and preserves identity and vertical
composition. A 3-cell is a modification: a component 2-cell at every 1-cell,
natural against the two 2-transformer cell maps.

The concrete instance is H3's real residual run: the three-edge suffix is a
2-cell from the identity transformer to the constant output transformer, and
`precompCell` turns it into 3-cells at the strategy and drive hom-categories.
The word of that suffix is H4's long word, and its pi1 class is the class of
the shortcut word. H2's ordinary generalise/fold witness is the same
construction (`ordinaryHigherCell`).

Boundary: this is a strict endofunctor/modification layer on one hom-category,
not a 2-functor between the full 2-categories, not weak or pseudo data, not
3-truncation or HoTT/oo-groupoid data, and not a general supercompiler. `Path`
remains a forward-only walk, and no functor from the transformer 2-category into
`Pi1P` is claimed.
-/

namespace Transport.SCTransform2

open Transport.SCTransform
open Transport.SCExamples
open Transport.SCLocalization2

universe u

structure TwoTransformer {C D : Graph.{u}} where
  obj : Transformer C D → Transformer C D
  cell : {F F' : Transformer C D} → Cell F F' → Cell (obj F) (obj F')
  cell_id : ∀ (F : Transformer C D), cell (Cell.id F) = Cell.id (obj F)
  cell_vcomp : ∀ {F F' F'' : Transformer C D} (γ : Cell F' F'') (β : Cell F F'),
    cell (Cell.vcomp γ β) = Cell.vcomp (cell γ) (cell β)

namespace TwoTransformer

variable {C D : Graph.{u}}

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

theorem comp_assoc (M N F : TwoTransformer (C := C) (D := D)) :
    comp (comp M N) F = comp M (comp N F) := rfl

theorem comp_id_left (F : TwoTransformer (C := C) (D := D)) :
    comp id F = F := rfl

theorem comp_id_right (F : TwoTransformer (C := C) (D := D)) :
    comp F id = F := rfl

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

end TwoTransformer

structure ThreeCell {C D : Graph.{u}} (Φ Ψ : TwoTransformer (C := C) (D := D)) where
  component : (F : Transformer C D) → Cell (Φ.obj F) (Ψ.obj F)
  natural : ∀ {F F' : Transformer C D} (β : Cell F F'),
    Cell.vcomp (component F') (Φ.cell β) = Cell.vcomp (Ψ.cell β) (component F)

namespace ThreeCell

variable {C D : Graph.{u}} {Φ Ψ Χ : TwoTransformer (C := C) (D := D)}

theorem ext {α β : ThreeCell Φ Ψ} (h : ∀ F, α.component F = β.component F) : α = β := by
  cases α with
  | mk ac an =>
  cases β with
  | mk bc bn =>
  have hc : ac = bc := funext h
  subst hc
  rfl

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

theorem vcomp_assoc {Ω : TwoTransformer (C := C) (D := D)}
    (Τ : ThreeCell Χ Ω) (Θ : ThreeCell Ψ Χ) (Ξ : ThreeCell Φ Ψ) :
    vcomp (vcomp Τ Θ) Ξ = vcomp Τ (vcomp Θ Ξ) := by
  apply ext
  intro F
  exact (Cell.vcomp_assoc (Τ.component F) (Θ.component F) (Ξ.component F)).symm

theorem vcomp_id_left (Ξ : ThreeCell Φ Ψ) : vcomp (id Ψ) Ξ = Ξ := by
  apply ext
  intro F
  exact Cell.vcomp_id_left (Ξ.component F)

theorem vcomp_id_right (Ξ : ThreeCell Φ Ψ) : vcomp Ξ (id Φ) = Ξ := by
  apply ext
  intro F
  exact Cell.vcomp_id_right (Ξ.component F)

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

theorem precompCell_id (S : Transformer C C) :
    precompCell (C := C) (D := D) (Cell.id S) =
      id (TwoTransformer.precomp (C := C) (D := D) S) := by
  apply ext
  intro F
  exact (TwoTransformer.precomp (C := C) (D := D) S).cell_id F

theorem precompCell_vcomp {S S' S'' : Transformer C C}
    (γ : Cell S' S'') (β : Cell S S') :
    precompCell (C := C) (D := D) (Cell.vcomp γ β) =
      vcomp (precompCell (C := C) (D := D) γ)
        (precompCell (C := C) (D := D) β) := by
  apply ext
  intro F
  apply Cell.ext'
  intro a
  change Path.append (Path.nil (F.run (S.run a)))
      (F.mapPath (Path.append (β.path a) (γ.path a))) =
    Path.append (Path.append (Path.nil (F.run (S.run a))) (F.mapPath (β.path a)))
      (Path.append (Path.nil (F.run (S'.run a))) (F.mapPath (γ.path a)))
  rw [F.mapPath_append]
  rfl

end ThreeCell

/-! ## The concrete higher example on the real residual run -/

def runToOut : Transformer runGraph runGraph where
  run := fun _ => RunNode.n3
  mapPath := fun _ => Path.nil RunNode.n3
  mapPath_nil := fun _ => rfl
  mapPath_append := fun _ _ => rfl

def runSuffixCell : Cell (Transformer.id runGraph) runToOut where
  path := runSuffix
  natural := by
    intro i j e
    cases e with
    | e0 => exact congrArg (Path.cons RunRed.e0) (Path.append_nil (runSuffix RunNode.n1))
    | e1 => exact congrArg (Path.cons RunRed.e1) (Path.append_nil (runSuffix RunNode.n2))
    | e2 => exact congrArg (Path.cons RunRed.e2) (Path.append_nil (runSuffix RunNode.n3))

def runDriveCell : ThreeCell
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) (Transformer.id runGraph))
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) runToOut) :=
  ThreeCell.precompCell (C := runGraph) (D := revConfGraph) runSuffixCell

theorem runDriveCell_component_length :
    ((runDriveCell.component runDriveT).path RunNode.n0).length = 3 := rfl

theorem runDriveCell_component_nonempty :
    ((runDriveCell.component runDriveT).path RunNode.n0).length ≠ 0 := by
  rw [runDriveCell_component_length]
  decide

def runStrategyCell : ThreeCell
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) (Transformer.id runGraph))
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) runToOut) :=
  ThreeCell.precompCell (C := runGraph) (D := runGraph) runSuffixCell

theorem runStrategyCell_component_id :
    (runStrategyCell.component (Transformer.id runGraph)).path RunNode.n0 =
      runSuffix RunNode.n0 := rfl

theorem runStrategyCell_component_length :
    ((runStrategyCell.component (Transformer.id runGraph)).path RunNode.n0).length = 3 := rfl

theorem runStrategyTwoTransformers_ne :
    (TwoTransformer.precomp (C := runGraph) (D := runGraph) (Transformer.id runGraph)) ≠
      (TwoTransformer.precomp (C := runGraph) (D := runGraph) runToOut) := by
  intro h
  have hobj := congrArg
    (fun T : TwoTransformer (C := runGraph) (D := runGraph) =>
      T.obj (Transformer.id runGraph)) h
  have hrun := congrArg (fun F : Transformer runGraph runGraph => F.run RunNode.n0) hobj
  exact RunNode.noConfusion hrun

theorem runDriveTwoTransformers_ne :
    (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) (Transformer.id runGraph)) ≠
      (TwoTransformer.precomp (C := runGraph) (D := revConfGraph) runToOut) := by
  intro h
  have hobj := congrArg
    (fun T : TwoTransformer (C := runGraph) (D := revConfGraph) =>
      T.obj runDriveT) h
  have hrun := congrArg (fun F : Transformer runGraph revConfGraph => F.run RunNode.n0) hobj
  exact RevConf.noConfusion hrun

def pathToWord : {a b : RunNode} → Path RunRed a b → Zigzag RunS a b
  | _, _, .nil _ => Zigzag.nil _
  | _, _, .cons e p => Zigzag.fwd (runS_of e) (pathToWord p)

theorem runSuffixWord_eq_long :
    pathToWord (runSuffix RunNode.n0) = runLongWord := rfl

theorem runSuffixWord_length : (pathToWord (runSuffix RunNode.n0)).length = 3 := rfl

theorem runSuffixWord_pi1 :
    (Quot.mk (HomP runPresentation) (pathToWord (runSuffix RunNode.n0)) :
      Pi1P runPresentation RunNode.n0 RunNode.n3) =
      Quot.mk _ runShortcutWord := by
  rw [runSuffixWord_eq_long]
  exact runShortcut_eq_in_pi1.symm

/-! ## Ordinary fold/generalise coherence on H2's witness -/

def ordinaryHigherCell : ThreeCell
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.generaliseT.morph)
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.foldT.morph) :=
  ThreeCell.precompCell (C := Witness.W) (D := Witness.W) Witness.cellOne

theorem ordinaryHigherCell_component_id :
    (ordinaryHigherCell.component (Transformer.id Witness.W)).path Witness.Node.n0 =
      Witness.p₁ := rfl

theorem ordinaryHigherCell_length :
    ((ordinaryHigherCell.component (Transformer.id Witness.W)).path Witness.Node.n0).length = 1 := rfl

theorem ordinaryTwoTransformers_ne :
    (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.generaliseT.morph) ≠
      (TwoTransformer.precomp (C := Witness.W) (D := Witness.W) Witness.foldT.morph) := by
  intro h
  have hobj := congrArg
    (fun T : TwoTransformer (C := Witness.W) (D := Witness.W) =>
      T.obj (Transformer.id Witness.W)) h
  have hrun := congrArg (fun F : Transformer Witness.W Witness.W => F.run Witness.Node.n0) hobj
  exact Witness.Node.noConfusion hrun

end Transport.SCTransform2
