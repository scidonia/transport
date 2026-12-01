import Transport.SCLocalization
import Transport.SCTransform
import Transport.ResidualProtocol
import Transport.SCExamples

/-!
# The π₁-level free-groupoid localization

A relation-level free-groupoid presentation, built beside the strict
transformer/certificate 2-category of `Transport.SCTransform` (the
generating strict layer), together with its π₁ quotient:

* `Zigzag` words retain forward and backward steps of a relation `R`, with
  `append`, `reverse`, and a computable `length`;
* `Hom` is the free-groupoid 2-cell relation on parallel words (adjacent
  cancellation, congruence, and equivalence closure), and `Pi1` is its
  quotient, an ordinary groupoid;
* `Presentation` pairs a relation `R` with a supercompilation relation `S`,
  an inclusion, and a certificate word for each `S` edge; `HomP` is the
  homotopy on `S`-words together with the two certificate generators, and
  `Pi1P` its quotient;
* the inclusion `incPi1` and the extension `extendPi1` are mutually inverse
  at π₁, and the concrete instances on the reverse run and on a single
  self-loop witness that the localization is neither vacuous nor total.

Boundary:

* no identity type and no dependent transport;
* no CwF or ∞-groupoid model, and no π₂-or-higher claim;
* the π₁ quotient identifies only 2-cell-connected parallel 1-cells;
* `Transport.SCTransform.Path` remains a forward-only walk; `Zigzag`, `Hom`,
  and `Pi1` are built beside it, and `Path` is not reinterpreted as a
  groupoid;
* H2's strict transformer/certificate 2-category generates the certificate
  data; a same-category `Cell` inverse is impossible because
  `Transport.SCTransform.Path` is a forward-only walk with no cancellation
  (`Transport/SCTransform.lean:41-46`). Certificates are inverted in the
  opposite 2-category by `TransformerOp`, `CellOp`, and `CellOp_vcomp`; no
  functor from the transformer 2-category into `Pi1P` is claimed. The layers
  meet at the certificate field `cert` and, concretely, at
  `runLongPath_real`, `runCell`, and `runCellOp_path_length`; `Coherent`,
  `Cell.hcomp`, and `Witness.W` remain H2's own evidence;
* `TwoGroupoid` is `Prop`-valued in its 2-cells, the truncation that makes
  it a π₁-level presentation rather than a type-valued 2-groupoid.
-/

namespace Transport.SCLocalization2

open Transport.SCTransform
open Transport.SCExamples

universe u

inductive Zigzag {α : Type u} (R : α → α → Prop) : α → α → Type u where
  | nil (a : α) : Zigzag R a a
  | fwd {a b c : α} (e : R a b) (p : Zigzag R b c) : Zigzag R a c
  | bwd {a b c : α} (e : R b a) (p : Zigzag R b c) : Zigzag R a c

def Zigzag.length {α : Type u} {R : α → α → Prop} {a b : α} : Zigzag R a b → Nat
  | .nil _ => 0
  | .fwd _ p => Zigzag.length p + 1
  | .bwd _ p => Zigzag.length p + 1

def Zigzag.append {α : Type u} {R : α → α → Prop} {a b c : α} :
    Zigzag R a b → Zigzag R b c → Zigzag R a c
  | .nil _, q => q
  | .fwd e p, q => .fwd e (Zigzag.append p q)
  | .bwd e p, q => .bwd e (Zigzag.append p q)

@[simp] theorem Zigzag.nil_append {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.append (.nil a) p = p := rfl

theorem Zigzag.append_nil {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.append p (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | fwd e p ih => simp [Zigzag.append, ih]
  | bwd e p ih => simp [Zigzag.append, ih]

theorem Zigzag.append_assoc {α : Type u} {R : α → α → Prop} {a b c d : α}
    (p : Zigzag R a b) (q : Zigzag R b c) (r : Zigzag R c d) :
    Zigzag.append (Zigzag.append p q) r = Zigzag.append p (Zigzag.append q r) := by
  induction p with
  | nil _ => rfl
  | fwd e p ih => simp [Zigzag.append, ih]
  | bwd e p ih => simp [Zigzag.append, ih]

theorem Zigzag.length_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Zigzag R a b) (q : Zigzag R b c) :
    (Zigzag.append p q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Zigzag.append, Zigzag.length]
  | fwd e p ih => simp [Zigzag.append, Zigzag.length, ih, Nat.add_assoc, Nat.add_comm]
  | bwd e p ih => simp [Zigzag.append, Zigzag.length, ih, Nat.add_assoc, Nat.add_comm]

def Zigzag.reverse {α : Type u} {R : α → α → Prop} {a b : α} :
    Zigzag R a b → Zigzag R b a
  | .nil _ => .nil _
  | .fwd e p => Zigzag.append (Zigzag.reverse p) (.bwd e (.nil _))
  | .bwd e p => Zigzag.append (Zigzag.reverse p) (.fwd e (.nil _))

theorem Zigzag.reverse_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Zigzag R a b) (q : Zigzag R b c) :
    Zigzag.reverse (Zigzag.append p q) =
      Zigzag.append (Zigzag.reverse q) (Zigzag.reverse p) := by
  induction p with
  | nil _ => simp [Zigzag.append, Zigzag.reverse, Zigzag.append_nil]
  | fwd e p ih =>
      simp only [Zigzag.append, Zigzag.reverse]
      rw [ih, Zigzag.append_assoc]
  | bwd e p ih =>
      simp only [Zigzag.append, Zigzag.reverse]
      rw [ih, Zigzag.append_assoc]

theorem Zigzag.reverse_reverse {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.reverse (Zigzag.reverse p) = p := by
  induction p with
  | nil _ => rfl
  | fwd e p ih =>
      simp only [Zigzag.reverse]
      rw [Zigzag.reverse_append, ih]
      simp [Zigzag.reverse, Zigzag.append]
  | bwd e p ih =>
      simp only [Zigzag.reverse]
      rw [Zigzag.reverse_append, ih]
      simp [Zigzag.reverse, Zigzag.append]

inductive Hom {α : Type u} {R : α → α → Prop} : {a b : α} →
    Zigzag R a b → Zigzag R a b → Prop where
  | refl {a b : α} (p : Zigzag R a b) : Hom p p
  | symm {a b : α} {p q : Zigzag R a b} : Hom p q → Hom q p
  | trans {a b : α} {p q r : Zigzag R a b} : Hom p q → Hom q r → Hom p r
  | cancel_fwd_bwd {a b c : α} (e : R a b) (p : Zigzag R a c) :
      Hom (.fwd e (.bwd e p)) p
  | cancel_bwd_fwd {a b c : α} (e : R b a) (p : Zigzag R a c) :
      Hom (.bwd e (.fwd e p)) p
  | cons_fwd {a b c : α} (e : R a b) {p q : Zigzag R b c} : Hom p q →
      Hom (.fwd e p) (.fwd e q)
  | cons_bwd {a b c : α} (e : R b a) {p q : Zigzag R b c} : Hom p q →
      Hom (.bwd e p) (.bwd e q)
  | append_right {a b c : α} {p q : Zigzag R a b} (r : Zigzag R b c) : Hom p q →
      Hom (.append p r) (.append q r)

theorem Hom.ofEq {α : Type u} {R : α → α → Prop} {a b : α}
    {p q : Zigzag R a b} (h : p = q) : Hom p q := by
  subst h
  exact Hom.refl p

theorem Hom.append_congr_left {α : Type u} {R : α → α → Prop} {a b c : α}
    (r : Zigzag R a b) {p q : Zigzag R b c} (h : Hom p q) :
    Hom (Zigzag.append r p) (Zigzag.append r q) := by
  induction r with
  | nil _ => exact h
  | fwd e r ih => exact Hom.cons_fwd e (ih h)
  | bwd e r ih => exact Hom.cons_bwd e (ih h)

theorem Hom.reverse {α : Type u} {R : α → α → Prop} {a b : α}
    {p q : Zigzag R a b} (h : Hom p q) :
    Hom (Zigzag.reverse p) (Zigzag.reverse q) := by
  induction h with
  | refl p => exact Hom.refl _
  | symm _ ih => exact Hom.symm ih
  | trans _ _ ih1 ih2 => exact Hom.trans ih1 ih2
  | cancel_fwd_bwd e p =>
      exact Hom.trans
        (Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _)) (Zigzag.bwd e (Zigzag.nil _))))
        (Hom.trans
          (Hom.append_congr_left (Zigzag.reverse p) (Hom.cancel_fwd_bwd e (Zigzag.nil _)))
          (Hom.ofEq (Zigzag.append_nil (Zigzag.reverse p))))
  | cancel_bwd_fwd e p =>
      exact Hom.trans
        (Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _)) (Zigzag.fwd e (Zigzag.nil _))))
        (Hom.trans
          (Hom.append_congr_left (Zigzag.reverse p) (Hom.cancel_bwd_fwd e (Zigzag.nil _)))
          (Hom.ofEq (Zigzag.append_nil (Zigzag.reverse p))))
  | cons_fwd e _ ih => exact Hom.append_right (Zigzag.bwd e (Zigzag.nil _)) ih
  | cons_bwd e _ ih => exact Hom.append_right (Zigzag.fwd e (Zigzag.nil _)) ih
  | append_right r _ ih =>
      rw [Zigzag.reverse_append, Zigzag.reverse_append]
      exact Hom.append_congr_left (Zigzag.reverse r) ih

theorem Hom.append_reverse_self {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) :
    Hom (Zigzag.append p (Zigzag.reverse p)) (.nil a) := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      exact Hom.trans
        (Hom.ofEq (congrArg (Zigzag.fwd e)
          (Zigzag.append_assoc p (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _))).symm))
        (Hom.trans
          (Hom.append_right (Zigzag.bwd e (Zigzag.nil _)) (Hom.cons_fwd e ih))
          (Hom.cancel_fwd_bwd e (Zigzag.nil _)))
  | bwd e p ih =>
      exact Hom.trans
        (Hom.ofEq (congrArg (Zigzag.bwd e)
          (Zigzag.append_assoc p (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _))).symm))
        (Hom.trans
          (Hom.append_right (Zigzag.fwd e (Zigzag.nil _)) (Hom.cons_bwd e ih))
          (Hom.cancel_bwd_fwd e (Zigzag.nil _)))

theorem Hom.reverse_append_self {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) :
    Hom (Zigzag.append (Zigzag.reverse p) p) (.nil b) := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      exact Hom.trans
        (Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _)) (Zigzag.fwd e p)))
        (Hom.trans
          (Hom.append_congr_left (Zigzag.reverse p) (Hom.cancel_bwd_fwd e p))
          ih)
  | bwd e p ih =>
      exact Hom.trans
        (Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _)) (Zigzag.bwd e p)))
        (Hom.trans
          (Hom.append_congr_left (Zigzag.reverse p) (Hom.cancel_fwd_bwd e p))
          ih)

def Pi1 {α : Type u} (R : α → α → Prop) (a b : α) : Type u :=
  Quot (Hom (R := R) : Zigzag R a b → Zigzag R a b → Prop)

def Pi1.comp {α : Type u} {R : α → α → Prop} {a b c : α} :
    Pi1 R a b → Pi1 R b c → Pi1 R a c :=
  Quot.lift
    (fun p : Zigzag R a b =>
      Quot.lift (fun q : Zigzag R b c => Quot.mk _ (Zigzag.append p q))
        (fun q q' h => Quot.sound (Hom.append_congr_left p h)))
    (fun p p' h => by
      funext x
      induction x using Quot.ind with
      | _ q => exact Quot.sound (Hom.append_right q h))

def Pi1.id {α : Type u} {R : α → α → Prop} (a : α) : Pi1 R a a :=
  Quot.mk _ (Zigzag.nil a)

def Pi1.inv {α : Type u} {R : α → α → Prop} {a b : α} :
    Pi1 R a b → Pi1 R b a :=
  fun x => Quot.lift (fun p => Quot.mk _ (Zigzag.reverse p))
    (fun _ _ h => Quot.sound (Hom.reverse h)) x

theorem Pi1.comp_assoc {α : Type u} {R : α → α → Prop} {a b c d : α}
    (x : Pi1 R a b) (y : Pi1 R b c) (z : Pi1 R c d) :
    Pi1.comp (Pi1.comp x y) z = Pi1.comp x (Pi1.comp y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r => exact Quot.sound (Hom.ofEq (Zigzag.append_assoc p q r))

theorem Pi1.comp_id_left {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp (Pi1.id a) x = x := by
  induction x using Quot.ind with
  | _ p => rfl

theorem Pi1.comp_id_right {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp x (Pi1.id b) = x := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound (Hom.ofEq (Zigzag.append_nil p))

theorem Pi1.comp_inv_left {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp (Pi1.inv x) x = Pi1.id b := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound (Hom.reverse_append_self p)

theorem Pi1.comp_inv_right {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp x (Pi1.inv x) = Pi1.id a := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound (Hom.append_reverse_self p)

def pathReverse {α : Type u} {Red : α → α → Prop} {a b : α} :
    Transport.SCTransform.Path Red a b →
      Transport.SCTransform.Path (fun x y => Red y x) b a
  | .nil _ => .nil _
  | .cons e p => Path.append (pathReverse p) (.cons e (.nil _))

theorem pathReverse_cons {α : Type u} {Red : α → α → Prop} {a b c : α}
    (e : Red a b) (p : Path Red b c) :
    pathReverse (Path.cons e p) =
      Path.append (pathReverse p) (Path.cons e (Path.nil a)) := rfl

theorem pathReverse_append {α : Type u} {Red : α → α → Prop} {a b c : α}
    (p : Path Red a b) (q : Path Red b c) :
    pathReverse (Path.append p q) = Path.append (pathReverse q) (pathReverse p) := by
  induction p with
  | nil =>
      show pathReverse q = Path.append (pathReverse q) (Path.nil _)
      rw [Path.append_nil]
  | cons e p ih =>
      show Path.append (pathReverse (Path.append p q)) (Path.cons e (Path.nil _)) =
        Path.append (pathReverse q) (Path.append (pathReverse p) (Path.cons e (Path.nil _)))
      rw [ih, Path.append_assoc]

theorem pathReverse_reverse {α : Type u} {Red : α → α → Prop} {a b : α}
    (p : Path Red a b) : pathReverse (pathReverse p) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      rw [pathReverse_cons, pathReverse_append, ih]
      rfl

def GraphOp (G : Transport.SCTransform.Graph.{u}) : Transport.SCTransform.Graph.{u} :=
  ⟨G.Conf, fun a b => G.Red b a⟩

def TransformerOp {G H : Transport.SCTransform.Graph.{u}}
    (F : Transport.SCTransform.Transformer G H) :
    Transport.SCTransform.Transformer (GraphOp G) (GraphOp H) where
  run := F.run
  mapPath := fun p => pathReverse (F.mapPath (pathReverse p))
  mapPath_nil := fun a => congrArg pathReverse (F.mapPath_nil a)
  mapPath_append := by
    intro a b c p q
    exact (congrArg (fun t => pathReverse (F.mapPath t)) (pathReverse_append p q)).trans
      ((congrArg pathReverse (F.mapPath_append (pathReverse q) (pathReverse p))).trans
        (pathReverse_append (F.mapPath (pathReverse q)) (F.mapPath (pathReverse p))))

def CellOp {C D : Transport.SCTransform.Graph.{u}}
    {F G : Transport.SCTransform.Transformer C D}
    (β : Transport.SCTransform.Cell F G) :
    Transport.SCTransform.Cell (TransformerOp G) (TransformerOp F) where
  path := fun a => pathReverse (β.path a)
  natural := by
    intro a b e
    have hβ : Path.append (β.path b) (G.cert e) = Path.append (F.cert e) (β.path a) :=
      β.natural e
    show Path.append (pathReverse (β.path a)) (pathReverse (F.cert e)) =
      Path.append (pathReverse (G.cert e)) (pathReverse (β.path b))
    rw [← pathReverse_append, ← pathReverse_append, hβ]

theorem CellOp_vcomp {C D : Transport.SCTransform.Graph.{u}}
    {F G H : Transport.SCTransform.Transformer C D}
    (γ : Transport.SCTransform.Cell G H) (β : Transport.SCTransform.Cell F G) :
    CellOp (Transport.SCTransform.Cell.vcomp γ β) =
      Transport.SCTransform.Cell.vcomp (CellOp β) (CellOp γ) :=
  Cell.ext' (fun a => pathReverse_append (β.path a) (γ.path a))

theorem runCellOp_path_length :
    ((CellOp Transport.SCExamples.runCell).path Transport.SCExamples.RunNode.n0).length = 3 := rfl

structure TwoGroupoid (Obj : Type u) where
  Hom : Obj → Obj → Type u
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  Hom2 : ∀ {a b}, Hom a b → Hom a b → Prop
  Hom2_refl : ∀ {a b} (f : Hom a b), Hom2 f f
  Hom2_symm : ∀ {a b} {f g : Hom a b}, Hom2 f g → Hom2 g f
  Hom2_trans : ∀ {a b} {f g h : Hom a b}, Hom2 f g → Hom2 g h → Hom2 f h
  Hom2_congr : ∀ {a b c} {f f' : Hom a b} {g g' : Hom b c},
    Hom2 f f' → Hom2 g g' → Hom2 (comp f g) (comp f' g')
  id_comp : ∀ {a b} (f : Hom a b), Hom2 (comp (id a) f) f
  comp_id : ∀ {a b} (f : Hom a b), Hom2 (comp f (id b)) f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    Hom2 (comp (comp f g) h) (comp f (comp g h))
  inv_comp : ∀ {a b} (f : Hom a b), Hom2 (comp (inv f) f) (id b)
  comp_inv : ∀ {a b} (f : Hom a b), Hom2 (comp f (inv f)) (id a)

structure Presentation (α : Type u) where
  R : α → α → Prop
  S : α → α → Prop
  hRS : ∀ a b, R a b → S a b
  cert : ∀ a b, S a b → Zigzag R a b
  cert_R : ∀ {a b} (e : R a b), cert a b (hRS a b e) = Zigzag.fwd e (Zigzag.nil b)

def Presentation.inc (P : Presentation α) {a b : α} : Zigzag P.R a b → Zigzag P.S a b
  | .nil _ => .nil _
  | .fwd e p => .fwd (P.hRS _ _ e) (Presentation.inc P p)
  | .bwd e p => .bwd (P.hRS _ _ e) (Presentation.inc P p)

def Presentation.extend (P : Presentation α) {a b : α} : Zigzag P.S a b → Zigzag P.R a b
  | .nil _ => .nil _
  | .fwd e p => Zigzag.append (P.cert _ _ e) (Presentation.extend P p)
  | .bwd e p => Zigzag.append (Zigzag.reverse (P.cert _ _ e)) (Presentation.extend P p)

theorem Presentation.inc_append (P : Presentation α) {a b c : α}
    (p : Zigzag P.R a b) (q : Zigzag P.R b c) :
    P.inc (Zigzag.append p q) = Zigzag.append (P.inc p) (P.inc q) := by
  induction p with
  | nil _ => rfl
  | fwd e p ih => simp [Zigzag.append, Presentation.inc, ih]
  | bwd e p ih => simp [Zigzag.append, Presentation.inc, ih]

theorem Presentation.inc_reverse (P : Presentation α) {a b : α}
    (p : Zigzag P.R a b) :
    Hom (P.inc (Zigzag.reverse p)) (Zigzag.reverse (P.inc p)) := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      refine Hom.trans (Hom.ofEq (Presentation.inc_append P (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _)))) ?_
      exact Hom.append_right (P.inc (Zigzag.bwd e (Zigzag.nil _))) ih
  | bwd e p ih =>
      refine Hom.trans (Hom.ofEq (Presentation.inc_append P (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _)))) ?_
      exact Hom.append_right (P.inc (Zigzag.fwd e (Zigzag.nil _))) ih

inductive HomP {α : Type u} (P : Presentation α) : {a b : α} →
    Zigzag P.S a b → Zigzag P.S a b → Prop where
  | ofHom {a b : α} {p q : Zigzag P.S a b} : Hom p q → HomP P p q
  | cert {a b : α} (e : P.S a b) :
      HomP P (.fwd e (.nil b)) (P.inc (P.cert a b e))
  | cert_rev {a b : α} (e : P.S a b) :
      HomP P (.bwd e (.nil a)) (Zigzag.reverse (P.inc (P.cert a b e)))
  | symm {a b : α} {p q : Zigzag P.S a b} : HomP P p q → HomP P q p
  | trans {a b : α} {p q r : Zigzag P.S a b} : HomP P p q → HomP P q r → HomP P p r
  | cons_fwd {a b c : α} (e : P.S a b) {p q : Zigzag P.S b c} : HomP P p q →
      HomP P (.fwd e p) (.fwd e q)
  | cons_bwd {a b c : α} (e : P.S b a) {p q : Zigzag P.S b c} : HomP P p q →
      HomP P (.bwd e p) (.bwd e q)
  | append_right {a b c : α} {p q : Zigzag P.S a b} (r : Zigzag P.S b c) : HomP P p q →
      HomP P (.append p r) (.append q r)

def Pi1P {α : Type u} (P : Presentation α) (a b : α) : Type u :=
  Quot (HomP P : Zigzag P.S a b → Zigzag P.S a b → Prop)

theorem HomP.append_congr_left {α : Type u} (P : Presentation α) {a b c : α}
    (r : Zigzag P.S a b) {p q : Zigzag P.S b c} (h : HomP P p q) :
    HomP P (Zigzag.append r p) (Zigzag.append r q) := by
  induction r with
  | nil _ => exact h
  | fwd e r ih => exact HomP.cons_fwd e (ih h)
  | bwd e r ih => exact HomP.cons_bwd e (ih h)

theorem HomP.cert_inverted {α : Type u} (P : Presentation α) {a b : α} (e : P.S a b) :
    HomP P (P.inc (P.cert a b e)) (Zigzag.fwd e (.nil b)) :=
  HomP.symm (HomP.cert e)

def Pi1P.comp {α : Type u} (P : Presentation α) {a b c : α} :
    Pi1P P a b → Pi1P P b c → Pi1P P a c :=
  Quot.lift
    (fun p : Zigzag P.S a b =>
      Quot.lift (fun q : Zigzag P.S b c => Quot.mk _ (Zigzag.append p q))
        (fun q q' h => Quot.sound (HomP.append_congr_left P p h)))
    (fun p p' h => by
      funext x
      induction x using Quot.ind with
      | _ q => exact Quot.sound (HomP.append_right q h))

def Pi1P.id {α : Type u} (P : Presentation α) (a : α) : Pi1P P a a :=
  Quot.mk _ (Zigzag.nil a)

def Presentation.twoGroupoid (P : Presentation α) : TwoGroupoid α where
  Hom := fun a b => Zigzag P.S a b
  id := fun a => Zigzag.nil a
  comp := fun f g => Zigzag.append f g
  inv := fun f => Zigzag.reverse f
  Hom2 := fun f g => HomP P f g
  Hom2_refl := fun f => HomP.ofHom (Hom.refl f)
  Hom2_symm := fun h => HomP.symm h
  Hom2_trans := fun h1 h2 => HomP.trans h1 h2
  Hom2_congr := fun h1 h2 =>
    HomP.trans (HomP.append_right _ h1) (HomP.append_congr_left P _ h2)
  id_comp := fun f => HomP.ofHom (Hom.ofEq (Zigzag.nil_append f))
  comp_id := fun f => HomP.ofHom (Hom.ofEq (Zigzag.append_nil f))
  assoc := fun f g h => HomP.ofHom (Hom.ofEq (Zigzag.append_assoc f g h))
  inv_comp := fun f => HomP.ofHom (Hom.reverse_append_self f)
  comp_inv := fun f => HomP.ofHom (Hom.append_reverse_self f)

theorem inc_of_hom {α : Type u} (P : Presentation α) {a b : α}
    {p q : Zigzag P.R a b} (h : Hom p q) : HomP P (P.inc p) (P.inc q) := by
  induction h with
  | refl p => exact HomP.ofHom (Hom.refl _)
  | symm _ ih => exact HomP.symm ih
  | trans _ _ ih1 ih2 => exact HomP.trans ih1 ih2
  | cancel_fwd_bwd e p => exact HomP.ofHom (Hom.cancel_fwd_bwd (P.hRS _ _ e) (P.inc p))
  | cancel_bwd_fwd e p => exact HomP.ofHom (Hom.cancel_bwd_fwd (P.hRS _ _ e) (P.inc p))
  | cons_fwd e _ ih => exact HomP.cons_fwd (P.hRS _ _ e) ih
  | cons_bwd e _ ih => exact HomP.cons_bwd (P.hRS _ _ e) ih
  | append_right r _ ih =>
      simp only [Presentation.inc_append]
      exact HomP.append_right (P.inc r) ih

def incPi1 {α : Type u} (P : Presentation α) {a b : α} :
    Pi1 P.R a b → Pi1P P a b :=
  Quot.lift (fun p => Quot.mk _ (P.inc p)) (fun _ _ h => Quot.sound (inc_of_hom P h))

theorem incPi1_id {α : Type u} (P : Presentation α) (a : α) :
    incPi1 P (Pi1.id a) = Pi1P.id P a := rfl

theorem incPi1_comp {α : Type u} (P : Presentation α) {a b c : α}
    (x : Pi1 P.R a b) (y : Pi1 P.R b c) :
    incPi1 P (Pi1.comp x y) = Pi1P.comp P (incPi1 P x) (incPi1 P y) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Quot.sound (HomP.ofHom (Hom.ofEq (Presentation.inc_append P p q)))

theorem Presentation.extend_append (P : Presentation α) {a b c : α}
    (p : Zigzag P.S a b) (q : Zigzag P.S b c) :
    Hom (P.extend (Zigzag.append p q)) (Zigzag.append (P.extend p) (P.extend q)) := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      refine Hom.trans (Hom.append_congr_left (P.cert _ _ e) (ih q)) ?_
      exact Hom.ofEq (Zigzag.append_assoc (P.cert _ _ e) (P.extend p) (P.extend q)).symm
  | bwd e p ih =>
      refine Hom.trans (Hom.append_congr_left (Zigzag.reverse (P.cert _ _ e)) (ih q)) ?_
      exact Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse (P.cert _ _ e)) (P.extend p) (P.extend q)).symm

theorem Presentation.extend_inc (P : Presentation α) {a b : α}
    (p : Zigzag P.R a b) : Hom (P.extend (P.inc p)) p := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      simp only [Presentation.inc, Presentation.extend]
      rw [P.cert_R e]
      exact Hom.cons_fwd e ih
  | bwd e p ih =>
      simp only [Presentation.inc, Presentation.extend]
      rw [P.cert_R e]
      exact Hom.cons_bwd e ih

theorem Presentation.extend_reverse (P : Presentation α) {a b : α}
    (p : Zigzag P.S a b) : Hom (P.extend (Zigzag.reverse p)) (Zigzag.reverse (P.extend p)) := by
  induction p with
  | nil _ => exact Hom.refl _
  | fwd e p ih =>
      refine Hom.trans (Presentation.extend_append P (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _))) ?_
      refine Hom.trans (Hom.append_right (P.extend (Zigzag.bwd e (Zigzag.nil _))) ih) ?_
      refine Hom.trans (Hom.ofEq (congrArg (Zigzag.append (Zigzag.reverse (P.extend p)))
        (Zigzag.append_nil (Zigzag.reverse (P.cert _ _ e))))) ?_
      exact Hom.ofEq (Zigzag.reverse_append (P.cert _ _ e) (P.extend p)).symm
  | bwd e p ih =>
      refine Hom.trans (Presentation.extend_append P (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _))) ?_
      refine Hom.trans (Hom.append_right (P.extend (Zigzag.fwd e (Zigzag.nil _))) ih) ?_
      refine Hom.trans (Hom.ofEq (congrArg (Zigzag.append (Zigzag.reverse (P.extend p)))
        (Zigzag.append_nil (P.cert _ _ e)))) ?_
      exact Hom.ofEq (Eq.trans
        (Zigzag.reverse_append (Zigzag.reverse (P.cert _ _ e)) (P.extend p))
        (congrArg (Zigzag.append (Zigzag.reverse (P.extend p))) (Zigzag.reverse_reverse (P.cert _ _ e)))).symm

theorem extend_of_hom {α : Type u} (P : Presentation α) {a b : α}
    {p q : Zigzag P.S a b} (h : Hom p q) : Hom (P.extend p) (P.extend q) := by
  induction h with
  | refl p => exact Hom.refl _
  | symm _ ih => exact Hom.symm ih
  | trans _ _ ih1 ih2 => exact Hom.trans ih1 ih2
  | cancel_fwd_bwd e p =>
      refine Hom.trans (Hom.ofEq (Zigzag.append_assoc (P.cert _ _ e)
        (Zigzag.reverse (P.cert _ _ e)) (P.extend p)).symm) ?_
      exact Hom.append_right (P.extend p) (Hom.append_reverse_self (P.cert _ _ e))
  | cancel_bwd_fwd e p =>
      refine Hom.trans (Hom.ofEq (Zigzag.append_assoc (Zigzag.reverse (P.cert _ _ e))
        (P.cert _ _ e) (P.extend p)).symm) ?_
      exact Hom.append_right (P.extend p) (Hom.reverse_append_self (P.cert _ _ e))
  | cons_fwd e _ ih => exact Hom.append_congr_left (P.cert _ _ e) ih
  | cons_bwd e _ ih => exact Hom.append_congr_left (Zigzag.reverse (P.cert _ _ e)) ih
  | append_right r _ ih =>
      refine Hom.trans (Presentation.extend_append P _ r) ?_
      refine Hom.trans (Hom.append_right (P.extend r) ih) ?_
      exact (Presentation.extend_append P _ r).symm

theorem extend_respects {α : Type u} (P : Presentation α) {a b : α}
    {p q : Zigzag P.S a b} (h : HomP P p q) : Hom (P.extend p) (P.extend q) := by
  induction h with
  | ofHom h' => exact extend_of_hom P h'
  | cert e =>
      refine Hom.trans (Hom.ofEq (Zigzag.append_nil (P.cert _ _ e))) ?_
      exact Hom.symm (Presentation.extend_inc P (P.cert _ _ e))
  | cert_rev e =>
      refine Hom.trans (Hom.ofEq (Zigzag.append_nil (Zigzag.reverse (P.cert _ _ e)))) ?_
      refine Hom.trans (Hom.symm (Hom.reverse (Presentation.extend_inc P (P.cert _ _ e)))) ?_
      exact Hom.symm (Presentation.extend_reverse P (P.inc (P.cert _ _ e)))
  | symm _ ih => exact Hom.symm ih
  | trans _ _ ih1 ih2 => exact Hom.trans ih1 ih2
  | cons_fwd e _ ih => exact Hom.append_congr_left (P.cert _ _ e) ih
  | cons_bwd e _ ih => exact Hom.append_congr_left (Zigzag.reverse (P.cert _ _ e)) ih
  | append_right r _ ih =>
      refine Hom.trans (Presentation.extend_append P _ r) ?_
      refine Hom.trans (Hom.append_right (P.extend r) ih) ?_
      exact (Presentation.extend_append P _ r).symm

def extendPi1 {α : Type u} (P : Presentation α) {a b : α} :
    Pi1P P a b → Pi1 P.R a b :=
  Quot.lift (fun p => Quot.mk _ (P.extend p)) (fun _ _ h => Quot.sound (extend_respects P h))

theorem extendPi1_id {α : Type u} (P : Presentation α) (a : α) :
    extendPi1 P (Pi1P.id P a) = Pi1.id a := rfl

theorem extendPi1_comp {α : Type u} (P : Presentation α) {a b c : α}
    (x : Pi1P P a b) (y : Pi1P P b c) :
    extendPi1 P (Pi1P.comp P x y) =
      Pi1.comp (extendPi1 P x) (extendPi1 P y) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Quot.sound (Presentation.extend_append P p q)

theorem extend_inc_pi1 {α : Type u} (P : Presentation α) {a b : α}
    (x : Pi1 P.R a b) : extendPi1 P (incPi1 P x) = x := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound (Presentation.extend_inc P p)

theorem inc_extend_hom {α : Type u} (P : Presentation α) {a b : α}
    (p : Zigzag P.S a b) : HomP P (P.inc (P.extend p)) p := by
  induction p with
  | nil _ => exact HomP.ofHom (Hom.refl _)
  | fwd e p ih =>
      refine HomP.trans (HomP.ofHom (Hom.ofEq
        (Presentation.inc_append P (P.cert _ _ e) (P.extend p)))) ?_
      refine HomP.trans (HomP.append_right (P.inc (P.extend p)) (HomP.cert_inverted P e)) ?_
      exact HomP.cons_fwd e ih
  | bwd e p ih =>
      refine HomP.trans (HomP.ofHom (Hom.ofEq
        (Presentation.inc_append P (Zigzag.reverse (P.cert _ _ e)) (P.extend p)))) ?_
      exact HomP.trans
        (HomP.append_right (P.inc (P.extend p))
          (HomP.trans (HomP.ofHom (Presentation.inc_reverse P (P.cert _ _ e)))
            (HomP.symm (HomP.cert_rev e))))
        (HomP.cons_bwd e ih)

theorem inc_extend_pi1 {α : Type u} (P : Presentation α) {a b : α}
    (y : Pi1P P a b) : incPi1 P (extendPi1 P y) = y := by
  induction y using Quot.ind with
  | _ p => exact Quot.sound (inc_extend_hom P p)

theorem Zigzag.toEqvGen {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Transport.SCLocalization.EqvGen R a b := by
  induction p with
  | nil a => exact Transport.SCLocalization.EqvGen.refl a
  | fwd e p ih => exact Transport.SCLocalization.EqvGen.trans (Transport.SCLocalization.EqvGen.step e) ih
  | bwd e p ih =>
      exact Transport.SCLocalization.EqvGen.trans
        (Transport.SCLocalization.EqvGen.symm (Transport.SCLocalization.EqvGen.step e)) ih

theorem eqvGen_to_zigzag {α : Type u} {R : α → α → Prop} {a b : α}
    (h : Transport.SCLocalization.EqvGen R a b) : Nonempty (Zigzag R a b) := by
  induction h with
  | refl a => exact ⟨Zigzag.nil a⟩
  | step hab => exact ⟨Zigzag.fwd hab (Zigzag.nil _)⟩
  | symm _ ih =>
      obtain ⟨p⟩ := ih
      exact ⟨Zigzag.reverse p⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨p⟩ := ih1
      obtain ⟨q⟩ := ih2
      exact ⟨Zigzag.append p q⟩

theorem zigzag_nonempty_iff_eqvGen {α : Type u} {R : α → α → Prop} {a b : α} :
    Nonempty (Zigzag R a b) ↔ Transport.SCLocalization.EqvGen R a b := by
  constructor
  · rintro ⟨p⟩
    exact Zigzag.toEqvGen p
  · exact eqvGen_to_zigzag

theorem quot_nonempty_iff {α : Type u} (r : α → α → Prop) :
    Nonempty (Quot r) ↔ Nonempty α := by
  constructor
  · rintro ⟨q⟩
    induction q using Quot.ind with
    | _ a => exact ⟨a⟩
  · rintro ⟨a⟩
    exact ⟨Quot.mk r a⟩

theorem pi1_nonempty_iff {α : Type u} {R : α → α → Prop} {a b : α} :
    Nonempty (Pi1 R a b) ↔ Nonempty (Zigzag R a b) :=
  quot_nonempty_iff _

theorem pi1P_nonempty_iff {α : Type u} (P : Presentation α) {a b : α} :
    Nonempty (Pi1P P a b) ↔ Nonempty (Zigzag P.S a b) :=
  quot_nonempty_iff _

theorem cert_eqvGen {α : Type u} (P : Presentation α) {a b : α} (e : P.S a b) :
    Transport.SCLocalization.EqvGen P.R a b :=
  Zigzag.toEqvGen (P.cert a b e)

theorem pi0_boundary {α : Type u} (P : Presentation α) {a b : α} :
    Nonempty (Pi1P P a b) ↔ Transport.SCLocalization.EqvGen P.R a b := by
  constructor
  · intro h
    exact (Transport.SCLocalization.eqvGen_eq (R := P.R) (S := P.S) P.hRS
      (fun a b e => cert_eqvGen P e) a b).mp
      (zigzag_nonempty_iff_eqvGen.mp ((pi1P_nonempty_iff P).mp h))
  · intro h
    exact (pi1P_nonempty_iff P).mpr (zigzag_nonempty_iff_eqvGen.mpr
      ((Transport.SCLocalization.eqvGen_eq (R := P.R) (S := P.S) P.hRS
        (fun a b e => cert_eqvGen P e) a b).mpr h))

theorem pi0_components_agree {α : Type u} (P : Presentation α) {a b : α} :
    Nonempty (Pi1 P.R a b) ↔ Nonempty (Pi1P P a b) :=
  (pi1_nonempty_iff (R := P.R)).trans
    (zigzag_nonempty_iff_eqvGen.trans (pi0_boundary P).symm)

inductive RunS : Transport.SCExamples.RunNode → Transport.SCExamples.RunNode → Prop where
  | e0 : RunS .n0 .n1
  | e1 : RunS .n1 .n2
  | e2 : RunS .n2 .n3
  | shortcut : RunS .n0 .n3

set_option linter.defProp false in
def runS_of : ∀ {a b}, Transport.SCExamples.RunRed a b → RunS a b
  | _, _, .e0 => .e0
  | _, _, .e1 => .e1
  | _, _, .e2 => .e2

def runCert (a b : Transport.SCExamples.RunNode) (h : RunS a b) :
    Zigzag Transport.SCExamples.RunRed a b :=
  match a, b with
  | .n0, .n1 => Zigzag.fwd RunRed.e0 (Zigzag.nil RunNode.n1)
  | .n1, .n2 => Zigzag.fwd RunRed.e1 (Zigzag.nil RunNode.n2)
  | .n2, .n3 => Zigzag.fwd RunRed.e2 (Zigzag.nil RunNode.n3)
  | .n0, .n3 => Zigzag.fwd RunRed.e0 (Zigzag.fwd RunRed.e1 (Zigzag.fwd RunRed.e2 (Zigzag.nil RunNode.n3)))
  | .n0, .n0 => nomatch h
  | .n0, .n2 => nomatch h
  | .n1, .n0 => nomatch h
  | .n1, .n1 => nomatch h
  | .n1, .n3 => nomatch h
  | .n2, .n0 => nomatch h
  | .n2, .n1 => nomatch h
  | .n2, .n2 => nomatch h
  | .n3, .n0 => nomatch h
  | .n3, .n1 => nomatch h
  | .n3, .n2 => nomatch h
  | .n3, .n3 => nomatch h

theorem runCert_R : ∀ {a b} (e : Transport.SCExamples.RunRed a b),
    runCert a b (runS_of e) = Zigzag.fwd e (Zigzag.nil b) := by
  intro a b e
  cases e <;> rfl

def runPresentation : Presentation Transport.SCExamples.RunNode where
  R := Transport.SCExamples.RunRed
  S := RunS
  hRS := fun _ _ e => runS_of e
  cert := runCert
  cert_R := runCert_R

theorem runLongPath_real :
    Transport.SCExamples.revPath =
      Transport.SCTransform.Path.cons
        (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e0))
        (Transport.SCTransform.Path.cons
          (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e1))
          (Transport.SCTransform.Path.cons
            (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e2))
            (Transport.SCTransform.Path.nil Transport.SCExamples.s3))) := rfl

def runShortcutWord :
    Zigzag RunS Transport.SCExamples.RunNode.n0 Transport.SCExamples.RunNode.n3 :=
  Zigzag.fwd RunS.shortcut (Zigzag.nil Transport.SCExamples.RunNode.n3)

def runLongWord :
    Zigzag RunS Transport.SCExamples.RunNode.n0 Transport.SCExamples.RunNode.n3 :=
  Zigzag.fwd RunS.e0 (Zigzag.fwd RunS.e1 (Zigzag.fwd RunS.e2 (Zigzag.nil Transport.SCExamples.RunNode.n3)))

theorem runShortcutWord_length : runShortcutWord.length = 1 := rfl

theorem runLongWord_length : runLongWord.length = 3 := rfl

theorem runWords_ne : runShortcutWord ≠ runLongWord := by
  intro h
  have hl := congrArg Zigzag.length h
  rw [runShortcutWord_length, runLongWord_length] at hl
  exact absurd hl (by decide)

theorem runShortcut_hom : HomP runPresentation runShortcutWord runLongWord :=
  HomP.cert (P := runPresentation) RunS.shortcut

theorem runShortcut_eq_in_pi1 :
    (Quot.mk (HomP runPresentation) runShortcutWord :
      Pi1P runPresentation Transport.SCExamples.RunNode.n0
        Transport.SCExamples.RunNode.n3) = Quot.mk _ runLongWord :=
  Quot.sound runShortcut_hom

theorem runS_strict : RunS .n0 .n3 ∧ ¬ Transport.SCExamples.RunRed .n0 .n3 :=
  ⟨RunS.shortcut, by intro h; cases h⟩
theorem run_inclusion_roundtrip (x : Pi1 Transport.SCExamples.RunRed .n0 .n3) :
    extendPi1 runPresentation (incPi1 runPresentation x) = x :=
  extend_inc_pi1 runPresentation x
theorem run_certificate_roundtrip (y : Pi1P runPresentation .n0 .n3) :
    incPi1 runPresentation (extendPi1 runPresentation y) = y :=
  inc_extend_pi1 runPresentation y
theorem runEqv : Transport.SCLocalization.EqvGen Transport.SCExamples.RunRed .n0 .n3 :=
  Transport.SCLocalization.EqvGen.trans (Transport.SCLocalization.EqvGen.step RunRed.e0)
    (Transport.SCLocalization.EqvGen.trans (Transport.SCLocalization.EqvGen.step RunRed.e1)
      (Transport.SCLocalization.EqvGen.step RunRed.e2))
theorem runPi1_components :
    Nonempty (Pi1P runPresentation .n0 .n3) ↔
      Transport.SCLocalization.EqvGen Transport.SCExamples.RunRed .n0 .n3 :=
  pi0_boundary runPresentation
theorem runPi1_nonempty : Nonempty (Pi1P runPresentation .n0 .n3) :=
  runPi1_components.mpr runEqv

def loopR : Unit → Unit → Prop := fun _ _ => True
abbrev loopS : Unit → Unit → Prop := loopR
def loopCert (a b : Unit) (_ : loopS a b) : Zigzag loopR a b :=
  Zigzag.fwd trivial (Zigzag.nil ())
abbrev loopPresentation : Presentation Unit where
  R := loopR
  S := loopS
  hRS := fun _ _ h => h
  cert := loopCert
  cert_R := by
    intro a b e
    rfl

def loopLabel {a b : Unit} : Zigzag loopR a b → Int
  | .nil _ => 0
  | .fwd _ p => loopLabel p + 1
  | .bwd _ p => loopLabel p - 1

theorem loopLabel_append {a b c : Unit} (p : Zigzag loopR a b) (q : Zigzag loopR b c) :
    loopLabel (Zigzag.append p q) = loopLabel p + loopLabel q := by
  induction p with
  | nil => show loopLabel q = 0 + loopLabel q; omega
  | fwd e p ih =>
      show loopLabel (Zigzag.append p q) + 1 = (loopLabel p + 1) + loopLabel q
      rw [ih]; omega
  | bwd e p ih =>
      show loopLabel (Zigzag.append p q) - 1 = (loopLabel p - 1) + loopLabel q
      rw [ih]; omega

theorem loopLabel_reverse {a b : Unit} (p : Zigzag loopR a b) :
    loopLabel (Zigzag.reverse p) = - loopLabel p := by
  induction p with
  | nil => rfl
  | fwd e p ih =>
      show loopLabel (Zigzag.append (Zigzag.reverse p) (Zigzag.bwd e (Zigzag.nil _))) =
        -(loopLabel p + 1)
      rw [loopLabel_append, ih]
      show -loopLabel p + (0 - 1 : Int) = -(loopLabel p + 1)
      omega
  | bwd e p ih =>
      show loopLabel (Zigzag.append (Zigzag.reverse p) (Zigzag.fwd e (Zigzag.nil _))) =
        -(loopLabel p - 1)
      rw [loopLabel_append, ih]
      show -loopLabel p + (0 + 1 : Int) = -(loopLabel p - 1)
      omega

theorem loopLabel_hom {a b : Unit} {p q : Zigzag loopR a b} (h : Hom p q) :
    loopLabel p = loopLabel q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cancel_fwd_bwd e p =>
      show (loopLabel p - 1) + 1 = loopLabel p
      omega
  | cancel_bwd_fwd e p =>
      show (loopLabel p + 1) - 1 = loopLabel p
      omega
  | cons_fwd e _ ih =>
      exact congrArg (fun x => x + 1) ih
  | cons_bwd e _ ih =>
      exact congrArg (fun x => x - 1) ih
  | append_right r _ ih => rw [loopLabel_append, loopLabel_append, ih]

theorem loopLabel_homP {a b : Unit} {p q : Zigzag loopPresentation.S a b}
    (h : HomP loopPresentation p q) : loopLabel p = loopLabel q := by
  induction h with
  | ofHom h => exact loopLabel_hom h
  | cert e => rfl
  | cert_rev e =>
      rw [loopLabel_reverse]
      show (0 - 1 : Int) = -(0 + 1)
      rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_fwd e _ ih =>
      exact congrArg (fun x => x + 1) ih
  | cons_bwd e _ ih =>
      exact congrArg (fun x => x - 1) ih
  | append_right r _ ih => rw [loopLabel_append, loopLabel_append, ih]

def loopPi1Label {a b : Unit} : Pi1P loopPresentation a b → Int :=
  Quot.lift (fun p => loopLabel p) (fun _ _ h => loopLabel_homP h)

theorem loop_not_total :
    (Quot.mk (HomP loopPresentation)
        (Zigzag.fwd (R := loopS) trivial (Zigzag.nil ())) :
      Pi1P loopPresentation () ()) ≠
    Quot.mk (HomP loopPresentation)
      (Zigzag.fwd (R := loopS) (a := ()) (b := ()) trivial
        (Zigzag.fwd (R := loopS) trivial (Zigzag.nil ()))) := by
  intro h
  have h1 : loopPi1Label (a := ()) (b := ())
      (Quot.mk (HomP loopPresentation)
        (Zigzag.fwd (R := loopS) trivial (Zigzag.nil ()))) = 1 := rfl
  have h2 : loopPi1Label (a := ()) (b := ())
      (Quot.mk (HomP loopPresentation)
        (Zigzag.fwd (R := loopS) (a := ()) (b := ()) trivial
          (Zigzag.fwd (R := loopS) (a := ()) (b := ()) trivial (Zigzag.nil ())))) = 2 := rfl
  have h' := congrArg (loopPi1Label (a := ()) (b := ())) h
  rw [h1, h2] at h'
  exact absurd h' (by decide)

end Transport.SCLocalization2
