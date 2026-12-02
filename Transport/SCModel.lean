import Transport.SCTransform
import Transport.SCLocalization2
import Transport.ResidualProtocol

namespace Transport.SCModel

open Transport.SCTransform Transport.SCLocalization2 Transport.ResidualProtocol

universe u

/-!
# A 1-truncated CwF/groupoid model of the certificate calculus

The certificate calculus of `Transport.SCTransform` and the π₁ localization
of `Transport.SCLocalization2` are interpreted in a categorical model whose
base is a strict 1-groupoid and whose type layer is a category with families.

* `Groupoid` is a strict 1-groupoid, and `pi1Groupoid R` packs the π₁
  quotient `Pi1 R` with its groupoid laws as equalities. It is the base of
  the model.
* `CwF` is a category with families over that base. `cwfOf R` is the instance
  whose types over `a` are the slice objects `Σ b, Pi1 R a b` (`tyOf`),
  whose substitution precomposes the witness (`substTy`), and whose
  comprehension context, projection, and pairing are `extCtx`, `proj`, and
  `pairMor`.
* `fundGroupoid G` is the 1-truncated fundamental groupoid of a graph, with
  `Pi1 G.Red` as 1-cells and propositional equality of 1-cells as 2-cells;
  `GFunctor` and `fundFunctor` are functors between such groupoids.
* A forward `Path` embeds in the free-groupoid words as `pathToZig`; a
  `Transformer` acts on words (`mapZig`), descends to the π₁ quotient
  (`mapPi`), and induces `fundFunctor`. A `Cell` is interpreted as the π₁
  class `cellPi`, with its naturality square and its identity, vertical, and
  horizontal composition laws preserved.
* `interpPath`, `interpTy`, and `revPath` interpret a reduction path as a
  substitution, a goal as a type, and the residual `Reverse` run as a path.
* `loop_two_cells_distinct` separates two 1-cells over the loop relation
  `loopR`, so the model's hom is not a subsingleton where the base relation
  allows it.

## Fidelity

No functor from the transformer 2-category into a single groupoid is
claimed. `Path` is a forward-only walk with no inverse or cancellation, and
it is not reinterpreted as invertible. The interpretation assigns each
`Transformer` a functor between π₁ groupoids (`fundFunctor`) and each `Cell`
a π₁ class natural in that action (`cellPi_natural`); inversion happens only
on the localized quotient `Pi1`. The 2-cell composition laws claimed are
exactly `cellPi_id`, `cellPi_vcomp`, and `cellPi_hcomp`; no interchange law
and no bundled 2-functor are asserted.

## The term layer is a subsingleton

In a groupoid every display map is invertible, so a section of the
comprehension projection is determined by the projection, and the
comprehension law pins the pairing. The generic term former is therefore
subsingleton-valued, and the model carries its content at the 1-cell level:
`Tm := fun _ _ => PUnit` is the term layer of the groupoid comprehension.

## Truncation boundary

The model's 2-cells are the `Prop`-valued homotopy `Hom` of
`Transport.SCLocalization2` and `fundGroupoid`'s equality of 1-cells; both
are propositions, so the identity type is 1-truncated and there is no
3-cell data. The module declares no homotopy of a homotopy, no higher
coherence, and no type former of the object theory — no object-language
universes, no `Pi` or `Sigma` type former, and no inductive families: `Ty`
and `Tm` are the specific families this module declares (the `Σ` of `tyOf`
is the metalanguage's dependent pair, not an object-theory type former),
and this is not a term model. No univalence is available, since identity here is
proof-irrelevant and univalence is inconsistent over proof-irrelevant
equality (`Transport/UnivalenceObstruction.lean:69-76`). This is not the
Mltt object-theory CwF or its initiality, and no Cubical or ∞-groupoid model
is constructed.
-/

/-! ## The model data: strict 1-groupoids and a CwF over one -/

structure Groupoid (Obj : Type u) where
  Hom : Obj → Obj → Type u
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {a b} (f : Hom a b), comp (inv f) f = id b
  comp_inv : ∀ {a b} (f : Hom a b), comp f (inv f) = id a

def pi1Groupoid {α : Type u} (R : α → α → Prop) : Groupoid α where
  Hom := fun a b => Pi1 R a b
  id := Pi1.id
  comp := Pi1.comp
  inv := Pi1.inv
  id_comp := Pi1.comp_id_left
  comp_id := Pi1.comp_id_right
  assoc := Pi1.comp_assoc
  inv_comp := Pi1.comp_inv_left
  comp_inv := Pi1.comp_inv_right

structure CwF (Obj : Type u) where
  base : Groupoid Obj
  Ty : Obj → Type u
  subst : ∀ {a b : Obj}, base.Hom a b → Ty b → Ty a
  subst_id : ∀ {a} (A : Ty a), subst (base.id a) A = A
  subst_comp : ∀ {a b c} (s : base.Hom a b) (t : base.Hom b c) (A : Ty c),
    subst (base.comp s t) A = subst s (subst t A)
  Tm : (a : Obj) → Ty a → Type u
  tmSubst : ∀ {a b} (s : base.Hom a b) {A : Ty b}, Tm b A → Tm a (subst s A)
  tmSubst_id : ∀ {a} {A : Ty a} (t : Tm a A), HEq (tmSubst (base.id a) t) t
  tmSubst_comp : ∀ {a b c} (s : base.Hom a b) (t : base.Hom b c) {A : Ty c}
    (u : Tm c A), HEq (tmSubst (base.comp s t) u) (tmSubst s (tmSubst t u))
  ext : (a : Obj) → Ty a → Obj
  p : ∀ {a} (A : Ty a), base.Hom (ext a A) a
  q : ∀ {a} (A : Ty a), Tm (ext a A) (subst (p A) A)
  pair : ∀ {a b} (s : base.Hom a b) {A : Ty b}, Tm a (subst s A) → base.Hom a (ext b A)
  pair_p : ∀ {a b} (s : base.Hom a b) {A : Ty b} (t : Tm a (subst s A)),
    base.comp (pair s t) (p A) = s
  pair_q : ∀ {a b} (s : base.Hom a b) {A : Ty b} (t : Tm a (subst s A)),
    HEq (tmSubst (pair s t) (q A)) t
  pair_uniq : ∀ {a b} {A : Ty b} (u : base.Hom a (ext b A)),
    u = pair (base.comp u (p A))
      (Eq.mp (congrArg (Tm a) (subst_comp u (p A) A).symm) (tmSubst u (q A)))

def tyOf {α : Type u} (R : α → α → Prop) (a : α) : Type u :=
  Σ b : α, Pi1 R a b

def substTy {α : Type u} {R : α → α → Prop} {a b : α}
    (s : Pi1 R a b) (A : tyOf R b) : tyOf R a :=
  ⟨A.1, Pi1.comp s A.2⟩

theorem substTy_id {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) :
    substTy (Pi1.id a) A = A := by
  obtain ⟨b, p⟩ := A
  exact congrArg (Sigma.mk b) (Pi1.comp_id_left p)

theorem substTy_comp {α : Type u} {R : α → α → Prop} {a b c : α}
    (s : Pi1 R a b) (t : Pi1 R b c) (A : tyOf R c) :
    substTy (Pi1.comp s t) A = substTy s (substTy t A) := by
  obtain ⟨d, p⟩ := A
  exact congrArg (Sigma.mk d) (Pi1.comp_assoc s t p)

def extCtx {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) : α := A.1

def proj {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) :
    Pi1 R (extCtx A) a := Pi1.inv A.2

def pairMor {α : Type u} {R : α → α → Prop} {a b : α} (s : Pi1 R a b)
    {A : tyOf R b} : Pi1 R a (extCtx A) := Pi1.comp s A.2

theorem pairMor_p {α : Type u} {R : α → α → Prop} {a b : α} (s : Pi1 R a b)
    {A : tyOf R b} : Pi1.comp (pairMor s (A := A)) (proj A) = s := by
  simp [pairMor, proj, extCtx, Pi1.comp_assoc, Pi1.comp_inv_right, Pi1.comp_id_right]

theorem pairMor_uniq {α : Type u} {R : α → α → Prop} {a b : α} {A : tyOf R b}
    (u : Pi1 R a (extCtx A)) :
    u = pairMor (Pi1.comp u (proj A)) := by
  have h : Pi1.comp (Pi1.comp u (Pi1.inv A.2)) A.2 = u :=
    (Pi1.comp_assoc u (Pi1.inv A.2) A.2).trans
      ((congrArg (Pi1.comp u) (Pi1.comp_inv_left A.2)).trans (Pi1.comp_id_right u))
  rw [pairMor, proj]
  exact h.symm

def cwfOf {α : Type u} (R : α → α → Prop) : CwF α where
  base := pi1Groupoid R
  Ty := tyOf R
  subst := substTy
  subst_id := substTy_id
  subst_comp := substTy_comp
  Tm := fun _ _ => PUnit
  tmSubst := fun _ _ _ => ⟨⟩
  tmSubst_id := by
    intro a A t
    exact heq_of_eq (Subsingleton.elim _ _)
  tmSubst_comp := by
    intro a b c s t A u
    exact HEq.refl PUnit.unit
  ext := fun _ A => extCtx A
  p := fun A => proj A
  q := fun _ => PUnit.unit
  pair := by
    intro a b s A t
    exact pairMor s
  pair_p := by
    intro a b s A t
    exact pairMor_p s
  pair_q := by
    intro a b s A t
    exact heq_of_eq (Subsingleton.elim _ _)
  pair_uniq := fun u => pairMor_uniq u

theorem CwF.transport_refl {Obj : Type u} (M : CwF Obj) {a : Obj} (A : M.Ty a) :
    M.subst (M.base.id a) A = A :=
  M.subst_id A

theorem CwF.transport_comp {Obj : Type u} (M : CwF Obj) {a b c : Obj}
    (s : M.base.Hom a b) (t : M.base.Hom b c) (A : M.Ty c) :
    M.subst (M.base.comp s t) A = M.subst s (M.subst t A) :=
  M.subst_comp s t A

theorem CwF.transport_congr {Obj : Type u} (M : CwF Obj) {a b : Obj}
    {s t : M.base.Hom a b} (h : s = t) (A : M.Ty b) :
    M.subst s A = M.subst t A := by
  rw [h]

theorem CwF.transport_inv {Obj : Type u} (M : CwF Obj) {a b : Obj}
    (s : M.base.Hom a b) (A : M.Ty b) :
    M.subst (M.base.inv s) (M.subst s A) = A := by
  rw [← M.subst_comp, M.base.inv_comp, M.subst_id]

/-! ## Interpreting the transformer 2-category at π₁ -/

def pathToZig {α : Type u} {R : α → α → Prop} {a b : α} :
    Path R a b → Zigzag R a b
  | .nil _ => .nil _
  | .cons e p => .fwd e (pathToZig p)

theorem pathToZig_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Path R a b) (q : Path R b c) :
    pathToZig (Path.append p q) = Zigzag.append (pathToZig p) (pathToZig q) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.append, pathToZig, ih]; rfl

def mapZig {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf} :
    Zigzag G.Red a b → Zigzag H.Red (F.run a) (F.run b)
  | .nil _ => .nil _
  | .fwd e p => Zigzag.append (pathToZig (F.cert e)) (mapZig F p)
  | .bwd e p => Zigzag.append (Zigzag.reverse (pathToZig (F.cert e))) (mapZig F p)

theorem mapZig_append {G H : Graph.{u}} (F : Transformer G H) {a b c : G.Conf}
    (p : Zigzag G.Red a b) (q : Zigzag G.Red b c) :
    mapZig F (Zigzag.append p q) = Zigzag.append (mapZig F p) (mapZig F q) := by
  induction p with
  | nil => rfl
  | fwd e p ih => simp only [Zigzag.append, mapZig, ih, Zigzag.append_assoc]
  | bwd e p ih => simp only [Zigzag.append, mapZig, ih, Zigzag.append_assoc]

theorem mapZig_fwd_nil {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf}
    (e : G.Red a b) :
    mapZig F (Zigzag.fwd e (Zigzag.nil b)) = pathToZig (F.cert e) := by
  simp [mapZig, Zigzag.append_nil]

theorem mapZig_bwd_nil {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf}
    (e : G.Red a b) :
    mapZig F (Zigzag.bwd e (Zigzag.nil a)) = Zigzag.reverse (pathToZig (F.cert e)) := by
  simp [mapZig, Zigzag.append_nil]

theorem mapZig_respects {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf}
    {p q : Zigzag G.Red a b} (h : Hom p q) : Hom (mapZig F p) (mapZig F q) := by
  induction h with
  | refl p => exact Hom.refl _
  | symm _ ih => exact Hom.symm ih
  | trans _ _ ih1 ih2 => exact Hom.trans ih1 ih2
  | cancel_fwd_bwd e p =>
      show Hom (Zigzag.append (pathToZig (F.cert e))
          (Zigzag.append (Zigzag.reverse (pathToZig (F.cert e))) (mapZig F p)))
        (mapZig F p)
      rw [← Zigzag.append_assoc]
      simpa using Hom.append_right (mapZig F p)
        (Hom.append_reverse_self (pathToZig (F.cert e)))
  | cancel_bwd_fwd e p =>
      show Hom (Zigzag.append (Zigzag.reverse (pathToZig (F.cert e)))
          (Zigzag.append (pathToZig (F.cert e)) (mapZig F p)))
        (mapZig F p)
      rw [← Zigzag.append_assoc]
      simpa using Hom.append_right (mapZig F p)
        (Hom.reverse_append_self (pathToZig (F.cert e)))
  | cons_fwd e _ ih => exact Hom.append_congr_left _ ih
  | cons_bwd e _ ih => exact Hom.append_congr_left _ ih
  | append_right r _ ih =>
      rw [mapZig_append, mapZig_append]
      exact Hom.append_right (mapZig F r) ih

def mapPi {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf} :
    Pi1 G.Red a b → Pi1 H.Red (F.run a) (F.run b) :=
  Quot.lift (fun p => Quot.mk _ (mapZig F p))
    (fun _ _ h => Quot.sound (mapZig_respects F h))

theorem Pi1.comp_mk_mk {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Zigzag R a b) (q : Zigzag R b c) :
    Pi1.comp (Quot.mk _ p) (Quot.mk _ q) = Quot.mk _ (Zigzag.append p q) := rfl

theorem mapPi_mk {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf}
    (p : Zigzag G.Red a b) :
    mapPi F (Quot.mk _ p) = Quot.mk _ (mapZig F p) := rfl

theorem mapPi_one {G H : Graph.{u}} (F : Transformer G H) (a : G.Conf) :
    mapPi F (Pi1.id a) = Pi1.id (F.run a) := rfl

theorem mapPi_mul {G H : Graph.{u}} (F : Transformer G H) {a b c : G.Conf}
    (p : Pi1 G.Red a b) (q : Pi1 G.Red b c) :
    mapPi F (Pi1.comp p q) = Pi1.comp (mapPi F p) (mapPi F q) := by
  induction p using Quot.ind with
  | _ p =>
      induction q using Quot.ind with
      | _ q =>
          simp only [Pi1.comp_mk_mk, mapPi_mk, mapZig_append]
          rfl

theorem mapZig_id {G : Graph.{u}} {a b : G.Conf} (p : Zigzag G.Red a b) :
    mapZig (Transformer.id G) p = p := by
  induction p with
  | nil => rfl
  | fwd e p ih =>
      show Zigzag.append (pathToZig ((Transformer.id G).cert e))
          (mapZig (Transformer.id G) p) = Zigzag.fwd e p
      rw [ih]
      rfl
  | bwd e p ih =>
      show Zigzag.append (Zigzag.reverse (pathToZig ((Transformer.id G).cert e)))
          (mapZig (Transformer.id G) p) = Zigzag.bwd e p
      rw [ih]
      rfl

theorem mapPi_id {G : Graph.{u}} {a b : G.Conf} (x : Pi1 G.Red a b) :
    mapPi (Transformer.id G) x = x := by
  induction x using Quot.ind with
  | _ p =>
      show Quot.mk _ (mapZig (Transformer.id G) p) = Quot.mk _ p
      rw [mapZig_id]
      rfl

theorem mapZig_pathToZig {G H : Graph.{u}} (L : Transformer G H) {a b : G.Conf}
    (p : Path G.Red a b) :
    mapZig L (pathToZig p) = pathToZig (L.mapPath p) := by
  induction p with
  | nil => rw [L.mapPath_nil]; rfl
  | cons e p ih =>
      have h : L.mapPath (Path.cons e p) =
          Path.append (L.mapPath (Path.cons e (Path.nil _))) (L.mapPath p) :=
        L.mapPath_append (Path.cons e (Path.nil _)) p
      rw [h, pathToZig_append]
      simp only [pathToZig, mapZig, ih, Transformer.cert]

theorem mapZig_reverse {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf}
    (p : Zigzag G.Red a b) :
    mapZig F (Zigzag.reverse p) = Zigzag.reverse (mapZig F p) := by
  induction p with
  | nil => rfl
  | fwd e p ih =>
      simp [Zigzag.reverse, mapZig, mapZig_append, ih,
        Zigzag.reverse_append, Zigzag.append_nil]
  | bwd e p ih =>
      simp [Zigzag.reverse, mapZig, mapZig_append, ih,
        Zigzag.reverse_append, Zigzag.reverse_reverse, Zigzag.append_nil]

theorem mapZig_comp {G H K : Graph.{u}} (L : Transformer H K) (F : Transformer G H)
    {a b : G.Conf} (p : Zigzag G.Red a b) :
    mapZig (Transformer.comp L F) p = mapZig L (mapZig F p) := by
  induction p with
  | nil => rfl
  | fwd e p ih =>
      show Zigzag.append (pathToZig (L.mapPath (F.cert e)))
          (mapZig (Transformer.comp L F) p)
        = mapZig L (Zigzag.append (pathToZig (F.cert e)) (mapZig F p))
      rw [mapZig_append, ih, mapZig_pathToZig]
      rfl
  | bwd e p ih =>
      show Zigzag.append (Zigzag.reverse (pathToZig (L.mapPath (F.cert e))))
          (mapZig (Transformer.comp L F) p)
        = mapZig L (Zigzag.append (Zigzag.reverse (pathToZig (F.cert e))) (mapZig F p))
      rw [mapZig_append, ih, mapZig_reverse, mapZig_pathToZig]
      rfl

theorem mapPi_comp {G H K : Graph.{u}} (L : Transformer H K) (F : Transformer G H)
    {a b : G.Conf} (x : Pi1 G.Red a b) :
    mapPi (Transformer.comp L F) x = mapPi L (mapPi F x) := by
  induction x using Quot.ind with
  | _ p =>
      show Quot.mk _ (mapZig (Transformer.comp L F) p)
        = Quot.mk _ (mapZig L (mapZig F p))
      rw [mapZig_comp]
      rfl

def cellPi {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) (a : C.Conf) :
    Pi1 D.Red (F.run a) (G.run a) :=
  Quot.mk _ (pathToZig (β.path a))

theorem cellPi_natural {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G)
    {a b : C.Conf} (e : C.Red a b) :
    Pi1.comp (cellPi β a) (mapPi G (Quot.mk _ (Zigzag.fwd e (Zigzag.nil b)))) =
      Pi1.comp (mapPi F (Quot.mk _ (Zigzag.fwd e (Zigzag.nil b)))) (cellPi β b) := by
  simp only [cellPi, mapPi_mk, mapZig_fwd_nil, Pi1.comp_mk_mk]
  apply Quot.sound
  apply Hom.ofEq
  rw [← pathToZig_append, ← pathToZig_append, β.natural e]

theorem cellPi_id {C D : Graph.{u}} (F : Transformer C D) (a : C.Conf) :
    cellPi (Cell.id F) a = Pi1.id (F.run a) := rfl

theorem cellPi_vcomp {C D : Graph.{u}} {F G H : Transformer C D}
    (γ : Cell G H) (β : Cell F G) (a : C.Conf) :
    cellPi (Cell.vcomp γ β) a = Pi1.comp (cellPi β a) (cellPi γ a) := by
  change Quot.mk _ (pathToZig (Path.append (β.path a) (γ.path a))) =
    Pi1.comp (Quot.mk _ (pathToZig (β.path a)))
      (Quot.mk _ (pathToZig (γ.path a)))
  rw [pathToZig_append]
  rfl

theorem cellPi_hcomp {C D E : Graph.{u}} {F F' : Transformer C D}
    {L L' : Transformer D E} (β : Cell L L') (α : Cell F F') (a : C.Conf) :
    cellPi (Cell.hcomp β α) a = Pi1.comp (cellPi β (F.run a)) (mapPi L' (cellPi α a)) := by
  change Quot.mk _ (pathToZig
      (Path.append (β.path (F.run a)) (L'.mapPath (α.path a)))) =
    Pi1.comp (Quot.mk _ (pathToZig (β.path (F.run a))))
      (mapPi L' (Quot.mk _ (pathToZig (α.path a))))
  rw [pathToZig_append, mapPi_mk, mapZig_pathToZig]
  rfl

/-! ## Functors of fundamental groupoids -/

def fundGroupoid (G : Graph.{u}) : TwoGroupoid G.Conf where
  Hom := Pi1 G.Red
  id := Pi1.id
  comp := fun f g => Pi1.comp f g
  inv := fun f => Pi1.inv f
  Hom2 := fun f g => f = g
  Hom2_refl := fun _ => rfl
  Hom2_symm := fun h => h.symm
  Hom2_trans := fun h1 h2 => h1.trans h2
  Hom2_congr := fun h1 h2 => by rw [h1, h2]
  id_comp := Pi1.comp_id_left
  comp_id := Pi1.comp_id_right
  assoc := Pi1.comp_assoc
  inv_comp := Pi1.comp_inv_left
  comp_inv := Pi1.comp_inv_right

structure GFunctor {O₁ O₂ : Type u} (A : TwoGroupoid O₁) (B : TwoGroupoid O₂) where
  obj : O₁ → O₂
  map : ∀ {a b}, A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)

def fundFunctor {G H : Graph.{u}} (F : Transformer G H) :
    GFunctor (fundGroupoid G) (fundGroupoid H) where
  obj := F.run
  map := fun f => mapPi F f
  map_id := fun a => mapPi_one F a
  map_comp := fun f g => mapPi_mul F f g

/-! ## Paths as substitutions and goals as types -/

def interpPath {α : Type u} {R : α → α → Prop} {a b : α} (p : Path R a b) :
    Pi1 R a b := Quot.mk _ (pathToZig p)

theorem interpPath_nil {α : Type u} {R : α → α → Prop} (a : α) :
    interpPath (Path.nil a : Path R a a) = Pi1.id a := rfl

theorem interpPath_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Path R a b) (q : Path R b c) :
    interpPath (Path.append p q) = Pi1.comp (interpPath p) (interpPath q) := by
  unfold interpPath
  rw [pathToZig_append]
  rfl

def interpTy {α : Type u} {R : α → α → Prop} {a b : α} (p : Path R a b) :
    tyOf R a := ⟨b, interpPath p⟩

theorem interpTy_proj_comp {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Path R a b) :
    Pi1.comp (proj (interpTy p)) (interpPath p) = Pi1.id b := by
  show Pi1.comp (Pi1.inv (interpPath p)) (interpPath p) = Pi1.id b
  exact Pi1.comp_inv_left (interpPath p)

/-! ## The residual run as a path, and a non-degeneracy witness -/

abbrev revProgram : Program Unit Nat (Term Nat) := Reverse.program (α := Nat)

abbrev revStart : State revProgram := .call (Reverse.call [1, 2] ([] : List Nat)) []

abbrev revOut : State revProgram := .ret (Reverse.listTerm [2, 1])

def revPath : Path (Step revProgram) revStart revOut :=
  Path.cons
    (Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil []))
    (Path.cons
      (Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) []))
      (Path.cons
        (Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) []))
        (Path.nil revOut)))

theorem rev_transport_computes :
    substTy (interpPath revPath)
      (⟨revOut, Pi1.id revOut⟩ : tyOf (Step revProgram) revOut) =
    (⟨revOut, interpPath revPath⟩ : tyOf (Step revProgram) revStart) := by
  show (⟨revOut, Pi1.comp (interpPath revPath) (Pi1.id revOut)⟩ :
      tyOf (Step revProgram) revStart) =
    (⟨revOut, interpPath revPath⟩ : tyOf (Step revProgram) revStart)
  simp only [Pi1.comp_id_right]

def loopPi1Label {a b : Unit} : Pi1 loopR a b → Int :=
  Quot.lift (fun p => loopLabel p) (fun _ _ h => loopLabel_hom h)

theorem loop_two_cells_distinct :
    (Quot.mk (Hom (R := loopR)) (Zigzag.fwd trivial (Zigzag.nil ())) : Pi1 loopR () ()) ≠
      (Quot.mk (Hom (R := loopR))
        (Zigzag.fwd (a := ()) (b := ()) trivial
          (Zigzag.fwd (a := ()) (b := ()) trivial (Zigzag.nil ()))) :
        Pi1 loopR () ()) := by
  intro h
  have h1 : loopPi1Label (a := ()) (b := ())
      (Quot.mk (Hom (R := loopR)) (Zigzag.fwd trivial (Zigzag.nil ()))) = 1 := rfl
  have h2 : loopPi1Label (a := ()) (b := ())
      (Quot.mk (Hom (R := loopR))
        (Zigzag.fwd (a := ()) (b := ()) trivial
          (Zigzag.fwd (a := ()) (b := ()) trivial (Zigzag.nil ())))) = 2 := rfl
  have hh := congrArg (loopPi1Label (a := ()) (b := ())) h
  rw [h1, h2] at hh
  exact absurd hh (by decide)

end Transport.SCModel
