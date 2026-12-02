import Std

/-!
# 1-transformers and the certificate 2-category

A kernel-checked presentation of supercompilation steps as a strict
2-category. The 0-cells are configuration graphs `Graph`: a carrier type with
a one-step reduction relation. The 1-cells `Transformer G H` are graph
morphisms retaining an image function `run` and a path lift `mapPath`, with the
functor laws. The 2-cells `Cell F G` are `Type`-valued families of reduction
paths in the target graph, natural in the source step: a certificate against a
reduction path rather than a proposition asserting agreement.

The four primitive 1-transformer kinds are `Kind.drive`, `Kind.generalise`,
`Kind.fold`, and `Kind.compute`, carried by a `KindedTransformer` presentation
whose underlying 1-cell is the graph morphism. Vertical 2-cell composition is
path concatenation and horizontal composition is whiskering by `mapPath`. The
coherence obligations for the two compositions --- associativity and unit laws
--- are bundled as the six fields of `Coherent` and discharged in `coherent`;
the interchange law is stated and proved separately as `Cell.interchange`.

The `Witness` namespace holds a small abstract instance --- three
configurations with a directed cycle and a self-loop at each --- that
exhibits the constructions it uses and separates distinct 2-cells by path
length.
No residual-program calling protocol, no supercompiler loop, and no higher
categorical or HoTT model is constructed here.
-/

namespace Transport.SCTransform

universe u

/-- A configuration graph: a carrier type with its one-step reduction relation. -/
structure Graph where
  Conf : Type u
  Red : Conf → Conf → Prop

/-- A reduction path: a `Type`-valued family of directed walks in a relation,
with the intermediate configurations retained. -/
inductive Path {α : Type u} (Red : α → α → Prop) : α → α → Type u where
  | nil (a : α) : Path Red a a
  | cons {a b c : α} (e : Red a b) (p : Path Red b c) : Path Red a c

namespace Path

/-- Concatenation of reduction paths, by recursion on the first path. -/
def append {α : Type u} {Red : α → α → Prop} {a b c : α} :
    Path Red a b → Path Red b c → Path Red a c
  | .nil _, q => q
  | .cons e p, q => .cons e (append p q)

@[simp] theorem nil_append {α : Type u} {Red : α → α → Prop} {a b : α}
    (p : Path Red a b) : append (Path.nil a) p = p := rfl

theorem append_nil {α : Type u} {Red : α → α → Prop} {a b : α}
    (p : Path Red a b) : append p (Path.nil b) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      show Path.cons e (Path.append p (Path.nil _)) = Path.cons e p
      rw [ih]

theorem append_assoc {α : Type u} {Red : α → α → Prop} {a b c d : α}
    (p : Path Red a b) (q : Path Red b c) (r : Path Red c d) :
    append (append p q) r = append p (append q r) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      show Path.cons e (Path.append (Path.append p q) r) =
        Path.cons e (Path.append p (Path.append q r))
      rw [ih]

/-- The length of a reduction path, counting its steps. -/
def length {α : Type u} {Red : α → α → Prop} {a b : α} : Path Red a b → Nat
  | .nil _ => 0
  | .cons _ p => length p + 1

end Path

/-- The four primitive 1-transformer kinds. -/
inductive Kind where
  | drive
  | generalise
  | fold
  | compute
  deriving DecidableEq, Repr

/-- A 1-cell of the certificate 2-category: a graph morphism carrying an image
function and a path lift, with the two functor laws. -/
structure Transformer (G H : Graph.{u}) where
  run : G.Conf → H.Conf
  mapPath : {a b : G.Conf} → Path G.Red a b → Path H.Red (run a) (run b)
  mapPath_nil : ∀ a : G.Conf, mapPath (Path.nil a) = Path.nil (run a)
  mapPath_append : ∀ {a b c : G.Conf} (p : Path G.Red a b) (q : Path G.Red b c),
    mapPath (Path.append p q) = Path.append (mapPath p) (mapPath q)

/-- The source graph of a 1-cell. -/
def Transformer.source {G H : Graph.{u}} (_ : Transformer G H) : Graph.{u} := G

/-- The target graph of a 1-cell. -/
def Transformer.target {G H : Graph.{u}} (_ : Transformer G H) : Graph.{u} := H

/-- The certificate a 1-transformer assigns to a single source reduction step:
the image path of the one-step path through that step. -/
def Transformer.cert {G H : Graph.{u}} (F : Transformer G H)
    {a b : G.Conf} (e : G.Red a b) : Path H.Red (F.run a) (F.run b) :=
  F.mapPath (Path.cons e (Path.nil b))

/-- The identity 1-cell on a graph. -/
def Transformer.id (G : Graph.{u}) : Transformer G G where
  run := fun a => a
  mapPath := fun p => p
  mapPath_nil := fun _ => rfl
  mapPath_append := fun _ _ => rfl

/-- Composition of 1-cells: image-function composition and path lifting by
composition. -/
def Transformer.comp {G H K : Graph.{u}} (L : Transformer H K) (F : Transformer G H) :
    Transformer G K where
  run := fun a => L.run (F.run a)
  mapPath := fun p => L.mapPath (F.mapPath p)
  mapPath_nil := fun a => by simp [F.mapPath_nil, L.mapPath_nil]
  mapPath_append := fun p q => by simp [F.mapPath_append, L.mapPath_append]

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

/-- A 1-transformer presentation: the primitive kind it presents together with
the 1-cell it presents as. -/
structure KindedTransformer (G H : Graph.{u}) where
  kind : Kind
  morph : Transformer G H

/-- A 2-cell between parallel 1-cells: a natural family of reduction paths in
the target graph, natural with respect to the images of source steps. -/
structure Cell {C D : Graph.{u}} (F G : Transformer C D) where
  path : (a : C.Conf) → Path D.Red (F.run a) (G.run a)
  natural : ∀ {a b : C.Conf} (e : C.Red a b),
    Path.append (path a) (G.cert e) = Path.append (F.cert e) (path b)

/-- Proof-only helper, not part of the certificate 2-category's interface:
two 2-cells between the same parallel 1-cells are equal when their path
families agree pointwise. This is where proof irrelevance of the naturality
fields is used. -/
theorem Cell.ext' {C D : Graph.{u}} {F G : Transformer C D} {β γ : Cell F G}
    (h : ∀ a, β.path a = γ.path a) : β = γ := by
  cases β with
  | mk bp bn =>
  cases γ with
  | mk gp gn =>
  have hb : bp = gp := funext h
  subst hb
  rfl

/-- Vertical composition of 2-cells: concatenation of the certificate paths. -/
def Cell.vcomp {C D : Graph.{u}} {F G H : Transformer C D}
    (γ : Cell G H) (β : Cell F G) : Cell F H where
  path := fun a => Path.append (β.path a) (γ.path a)
  natural := by
    intro a b e
    rw [Path.append_assoc, γ.natural e, ← Path.append_assoc, β.natural e, Path.append_assoc]

/-- The identity 2-cell on a 1-cell: the empty path at every configuration. -/
def Cell.id {C D : Graph.{u}} (F : Transformer C D) : Cell F F where
  path := fun a => Path.nil (F.run a)
  natural := by
    intro a b e
    simp [Path.append_nil]

/-- Naturality of a 2-cell at an arbitrary reduction path, by induction on the
path from the step-naturality field. -/
theorem Cell.naturalPath {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) :
    ∀ {a b : C.Conf} (p : Path C.Red a b),
      Path.append (β.path a) (G.mapPath p) = Path.append (F.mapPath p) (β.path b) := by
  intro a b p
  induction p with
  | nil =>
      rw [G.mapPath_nil, F.mapPath_nil, Path.append_nil, Path.nil_append]
  | cons e p ih =>
      have hG : G.mapPath (Path.cons e p) = Path.append (G.cert e) (G.mapPath p) :=
        G.mapPath_append (Path.cons e (Path.nil _)) p
      have hF : F.mapPath (Path.cons e p) = Path.append (F.cert e) (F.mapPath p) :=
        F.mapPath_append (Path.cons e (Path.nil _)) p
      rw [hG, hF, ← Path.append_assoc, β.natural e, Path.append_assoc, ih, ← Path.append_assoc]

/-- Horizontal composition of 2-cells: whisker the inner certificate path by
the outer 1-cell's path lifting, then concatenate with the outer certificate. -/
def Cell.hcomp {C D E : Graph.{u}} {F F' : Transformer C D} {L L' : Transformer D E}
    (β : Cell L L') (α : Cell F F') : Cell (L.comp F) (L'.comp F') where
  path := fun a => Path.append (β.path (F.run a)) (L'.mapPath (α.path a))
  natural := by
    intro a b e
    rw [show (L'.comp F').cert e = L'.mapPath (F'.cert e) from rfl]
    rw [show (L.comp F).cert e = L.mapPath (F.cert e) from rfl]
    calc Path.append (Path.append (β.path (F.run a)) (L'.mapPath (α.path a)))
            (L'.mapPath (F'.cert e))
        = Path.append (β.path (F.run a))
            (Path.append (L'.mapPath (α.path a)) (L'.mapPath (F'.cert e))) :=
          Path.append_assoc _ _ _
      _ = Path.append (β.path (F.run a))
            (L'.mapPath (Path.append (α.path a) (F'.cert e))) :=
          congrArg (Path.append (β.path (F.run a)))
            (L'.mapPath_append (α.path a) (F'.cert e)).symm
      _ = Path.append (β.path (F.run a))
            (L'.mapPath (Path.append (F.cert e) (α.path b))) :=
          congrArg (fun t => Path.append (β.path (F.run a)) (L'.mapPath t))
            (α.natural e)
      _ = Path.append (β.path (F.run a))
            (Path.append (L'.mapPath (F.cert e)) (L'.mapPath (α.path b))) :=
          congrArg (Path.append (β.path (F.run a)))
            (L'.mapPath_append (F.cert e) (α.path b))
      _ = Path.append (Path.append (β.path (F.run a)) (L'.mapPath (F.cert e)))
            (L'.mapPath (α.path b)) :=
          (Path.append_assoc (β.path (F.run a)) (L'.mapPath (F.cert e))
            (L'.mapPath (α.path b))).symm
      _ = Path.append (Path.append (L.mapPath (F.cert e)) (β.path (F.run b)))
            (L'.mapPath (α.path b)) :=
          congrArg (fun t => Path.append t (L'.mapPath (α.path b)))
            (Cell.naturalPath β (F.cert e))
      _ = Path.append (L.mapPath (F.cert e))
            (Path.append (β.path (F.run b)) (L'.mapPath (α.path b))) :=
          Path.append_assoc _ _ _

theorem Cell.vcomp_assoc {C D : Graph.{u}} {F G H K : Transformer C D}
    (δ : Cell H K) (γ : Cell G H) (β : Cell F G) :
    Cell.vcomp δ (Cell.vcomp γ β) = Cell.vcomp (Cell.vcomp δ γ) β := by
  apply Cell.ext'
  intro a
  simp only [Cell.vcomp, Path.append_assoc]

theorem Cell.vcomp_id_left {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) :
    Cell.vcomp (Cell.id G) β = β := by
  apply Cell.ext'
  intro a
  simp only [Cell.vcomp, Cell.id, Path.append_nil]

theorem Cell.vcomp_id_right {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) :
    Cell.vcomp β (Cell.id F) = β := by
  apply Cell.ext'
  intro a
  rfl

theorem Cell.hcomp_assoc {A B C D : Graph.{u}} {F F' : Transformer A B}
    {L L' : Transformer B C} {M M' : Transformer C D}
    (κ : Cell M M') (β : Cell L L') (α : Cell F F') :
    Cell.hcomp κ (Cell.hcomp β α) = Cell.hcomp (Cell.hcomp κ β) α := by
  apply Cell.ext'
  intro a
  simp only [Cell.hcomp, Transformer.comp]
  rw [M'.mapPath_append, ← Path.append_assoc]

theorem Cell.hcomp_id_left {C D : Graph.{u}} {F F' : Transformer C D} (α : Cell F F') :
    Cell.hcomp (Cell.id (Transformer.id D)) α = α := by
  apply Cell.ext'
  intro a
  rfl

theorem Cell.hcomp_id_right {C D : Graph.{u}} {F F' : Transformer C D} (β : Cell F F') :
    Cell.hcomp β (Cell.id (Transformer.id C)) = β := by
  apply Cell.ext'
  intro a
  show Path.append (β.path a) (F'.mapPath (Path.nil a)) = β.path a
  rw [F'.mapPath_nil, Path.append_nil]

theorem Cell.interchange {C D E : Graph.{u}}
    {F₀ F₁ F₂ : Transformer C D} {L₀ L₁ L₂ : Transformer D E}
    (β' : Cell L₁ L₂) (β : Cell L₀ L₁) (α' : Cell F₁ F₂) (α : Cell F₀ F₁) :
    Cell.vcomp (Cell.hcomp β' α') (Cell.hcomp β α) = Cell.hcomp (Cell.vcomp β' β) (Cell.vcomp α' α) := by
  apply Cell.ext'
  intro a
  simp only [Cell.hcomp, Cell.vcomp, Transformer.comp]
  calc Path.append (Path.append (β.path (F₀.run a)) (L₁.mapPath (α.path a)))
          (Path.append (β'.path (F₁.run a)) (L₂.mapPath (α'.path a)))
      = Path.append (β.path (F₀.run a))
          (Path.append (L₁.mapPath (α.path a))
            (Path.append (β'.path (F₁.run a)) (L₂.mapPath (α'.path a)))) :=
        Path.append_assoc _ _ _
    _ = Path.append (β.path (F₀.run a))
          (Path.append (Path.append (L₁.mapPath (α.path a)) (β'.path (F₁.run a)))
            (L₂.mapPath (α'.path a))) :=
        congrArg (Path.append (β.path (F₀.run a)))
          (Path.append_assoc (L₁.mapPath (α.path a)) (β'.path (F₁.run a))
            (L₂.mapPath (α'.path a))).symm
    _ = Path.append (β.path (F₀.run a))
          (Path.append (Path.append (β'.path (F₀.run a)) (L₂.mapPath (α.path a)))
            (L₂.mapPath (α'.path a))) :=
        congrArg (fun t => Path.append (β.path (F₀.run a))
            (Path.append t (L₂.mapPath (α'.path a))))
          (Cell.naturalPath β' (α.path a)).symm
    _ = Path.append (β.path (F₀.run a))
          (Path.append (β'.path (F₀.run a))
            (Path.append (L₂.mapPath (α.path a)) (L₂.mapPath (α'.path a)))) :=
        congrArg (Path.append (β.path (F₀.run a)))
          (Path.append_assoc (β'.path (F₀.run a)) (L₂.mapPath (α.path a))
            (L₂.mapPath (α'.path a)))
    _ = Path.append (β.path (F₀.run a))
          (Path.append (β'.path (F₀.run a))
            (L₂.mapPath (Path.append (α.path a) (α'.path a)))) :=
        congrArg (fun t => Path.append (β.path (F₀.run a))
            (Path.append (β'.path (F₀.run a)) t))
          (L₂.mapPath_append (α.path a) (α'.path a)).symm
    _ = Path.append (Path.append (β.path (F₀.run a)) (β'.path (F₀.run a)))
          (L₂.mapPath (Path.append (α.path a) (α'.path a))) :=
        (Path.append_assoc (β.path (F₀.run a)) (β'.path (F₀.run a))
          (L₂.mapPath (Path.append (α.path a) (α'.path a)))).symm

/-- The coherence obligations of the two 2-cell compositions --- associativity
and unit laws --- bundled as six explicit fields. The interchange law is stated
and proved separately as `Cell.interchange`. -/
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

theorem coherent : Coherent where
  vcomp_assoc := Cell.vcomp_assoc
  vcomp_id_left := Cell.vcomp_id_left
  vcomp_id_right := Cell.vcomp_id_right
  hcomp_assoc := Cell.hcomp_assoc
  hcomp_id_left := Cell.hcomp_id_left
  hcomp_id_right := Cell.hcomp_id_right

namespace Witness

/-- The witness carrier: three configurations. -/
inductive Node where
  | n0
  | n1
  | n2
  deriving DecidableEq, Repr

/-- The witness reduction relation: a directed cycle with a self-loop at each
configuration. -/
def WRed : Node → Node → Prop
  | .n0, .n0 => True
  | .n0, .n1 => True
  | .n1, .n1 => True
  | .n1, .n2 => True
  | .n2, .n2 => True
  | .n2, .n0 => True
  | _, _ => False

/-- The witness 0-cell. -/
def W : Graph where
  Conf := Node
  Red := WRed

/-- The drive presentation: the identity graph morphism. -/
def driveT : KindedTransformer W W where
  kind := .drive
  morph := Transformer.id W

/-- The generalise presentation: the constant morphism at `n1`. -/
def generaliseT : KindedTransformer W W where
  kind := .generalise
  morph :=
    { run := fun _ => .n1
      mapPath := fun {_a _b} _ => Path.nil (Node.n1)
      mapPath_nil := fun _ => rfl
      mapPath_append := fun _ _ => rfl }

/-- The fold presentation: the constant morphism at `n2`. -/
def foldT : KindedTransformer W W where
  kind := .fold
  morph :=
    { run := fun _ => .n2
      mapPath := fun {_a _b} _ => Path.nil (Node.n2)
      mapPath_nil := fun _ => rfl
      mapPath_append := fun _ _ => rfl }

/-- The compute presentation: the constant morphism at `n0`. -/
def computeT : KindedTransformer W W where
  kind := .compute
  morph :=
    { run := fun _ => .n0
      mapPath := fun {_a _b} _ => Path.nil (Node.n0)
      mapPath_nil := fun _ => rfl
      mapPath_append := fun _ _ => rfl }

/-- A one-step witness path from `n1` to `n2`. -/
def p₁ : Path W.Red Node.n1 Node.n2 :=
  .cons (a := Node.n1) (b := Node.n2) trivial (Path.nil (Node.n2))

/-- A two-step witness path from `n1` to `n2`, through the self-loop at `n2`. -/
def p₂ : Path W.Red Node.n1 Node.n2 :=
  .cons (a := Node.n1) (b := Node.n2) trivial
    (.cons (a := Node.n2) (b := Node.n2) trivial (Path.nil (Node.n2)))

/-- A two-step witness path from `n2` back to `n1`, through `n0`. -/
def pBack : Path W.Red Node.n2 Node.n1 :=
  .cons (a := Node.n2) (b := Node.n0) trivial
    (.cons (a := Node.n0) (b := Node.n1) trivial (Path.nil (Node.n1)))

theorem p₁_length : p₁.length = 1 := rfl

theorem p₂_length : p₂.length = 2 := rfl

theorem pBack_length : pBack.length = 2 := rfl

/-- The witness 2-cell with path component `p₁`. -/
def cellOne : Cell generaliseT.morph foldT.morph where
  path := fun _ => p₁
  natural := by
    intro _ _ _
    exact Path.append_nil p₁

/-- The witness 2-cell with path component `p₂`. -/
def cellTwo : Cell generaliseT.morph foldT.morph where
  path := fun _ => p₂
  natural := by
    intro _ _ _
    exact Path.append_nil p₂

/-- The witness 2-cell in the reverse direction. -/
def cellBack : Cell foldT.morph generaliseT.morph where
  path := fun _ => pBack
  natural := by
    intro _ _ _
    exact Path.append_nil pBack

/-- A vertical composite of two witness 2-cells. -/
def vertComp : Cell generaliseT.morph generaliseT.morph :=
  Cell.vcomp cellBack cellOne

theorem vertComp_length : (vertComp.path Node.n0).length = 3 := rfl

theorem vertComp_ne_nil : vertComp.path Node.n0 ≠ Path.nil (Node.n1) := by
  intro h
  have h1 : (vertComp.path Node.n0).length = 3 := vertComp_length
  rw [h] at h1
  exact absurd h1 (by decide)

/-- A horizontal composite of a witness 2-cell with a witness identity 2-cell,
between two distinct composite 1-cells. -/
def horizComp :
    Cell (generaliseT.morph.comp driveT.morph) (foldT.morph.comp driveT.morph) :=
  Cell.hcomp cellTwo (Cell.id driveT.morph)

theorem horizComp_length : (horizComp.path Node.n0).length = 2 := rfl

theorem horizComp_nonempty : (horizComp.path Node.n0).length ≠ 0 := by
  rw [horizComp_length]
  exact (by decide : (2 : Nat) ≠ 0)

theorem cellOne_ne_cellTwo : cellOne ≠ cellTwo := by
  intro h
  have h1 : (cellOne.path Node.n0).length = (cellTwo.path Node.n0).length := by rw [h]
  rw [show (cellOne.path Node.n0).length = 1 from rfl,
      show (cellTwo.path Node.n0).length = 2 from rfl] at h1
  exact absurd h1 (by decide)

theorem kinds_distinct : Kind.drive ≠ Kind.fold := by decide

theorem drive_ne_fold : driveT ≠ foldT := by
  intro h
  have h1 := congrArg (fun t : KindedTransformer W W => t.kind) h
  exact absurd (show Kind.drive = Kind.fold from h1) (by decide)

theorem generalise_morph_ne_fold_morph : generaliseT.morph ≠ foldT.morph := by
  intro h
  have h1 := congrArg (fun t : Transformer W W => t.run Node.n0) h
  exact absurd (show Node.n1 = Node.n2 from h1) (by decide)

theorem comp_runs_differ :
    (generaliseT.morph.comp driveT.morph).run Node.n0 ≠
      (foldT.morph.comp driveT.morph).run Node.n0 := by
  show Node.n1 ≠ Node.n2
  decide

end Witness

end Transport.SCTransform
