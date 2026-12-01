import Std

/-!
# Observation localization for supercompilation

For a graph relation `R` on a carrier `α` and a supercompilation relation `S`
that includes `R`, with every `S` edge already in the equivalence closure of
`R`, the two closures `EqvGen R` and `EqvGen S` coincide pointwise and as
relations, and every observation invariant on `R` lifts to a function on both
quotients, the two lifts agreeing under the induced class map.

This is the π0/observable-quotient layer: `EqvGen` classes are connected
components of the graph, and the quotient is a set of components, not a
higher-categorical path object.  No identity type, dependent transport, or
∞-groupoid model is constructed here, and no full HoTT model of the
supercompiling graph is claimed; the HoTT layer remains `cubical/`.
-/

namespace Transport.SCLocalization

universe u v

/-- The equivalence closure of a graph relation: the least reflexive,
symmetric, transitive relation containing the relation. -/
inductive EqvGen {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : EqvGen R a a
  | step {a b : α} : R a b → EqvGen R a b
  | symm {a b : α} : EqvGen R a b → EqvGen R b a
  | trans {a b c : α} : EqvGen R a b → EqvGen R b c → EqvGen R a c

/-- An observation is invariant on a graph when every edge preserves it. -/
def Invariant {α : Type u} {β : Type v} (R : α → α → Prop) (obs : α → β) : Prop :=
  ∀ a b, R a b → obs a = obs b

theorem eqvGen_refl {α : Type u} (R : α → α → Prop) (a : α) :
    EqvGen R a a := EqvGen.refl a

theorem eqvGen_symm {α : Type u} {R : α → α → Prop} {a b : α}
    (h : EqvGen R a b) : EqvGen R b a := by
  induction h with
  | refl a => exact EqvGen.refl a
  | step hab => exact EqvGen.symm (EqvGen.step hab)
  | symm _ ih => exact EqvGen.symm ih
  | trans _ _ ih1 ih2 => exact EqvGen.trans ih2 ih1

theorem eqvGen_trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (h1 : EqvGen R a b) (h2 : EqvGen R b c) : EqvGen R a c :=
  EqvGen.trans h1 h2

theorem eqvGen_of {α : Type u} {R : α → α → Prop} {a b : α}
    (h : R a b) : EqvGen R a b :=
  EqvGen.step h

theorem eqvGen_mono {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b) :
    ∀ {a b : α}, EqvGen R a b → EqvGen S a b := by
  intro a b h0
  induction h0 with
  | refl a => exact EqvGen.refl a
  | step hab => exact EqvGen.step (hRS _ _ hab)
  | symm _ ih => exact EqvGen.symm ih
  | trans _ _ ih1 ih2 => exact EqvGen.trans ih1 ih2

theorem eqvGen_le {α : Type u} {r s : α → α → Prop}
    (h : ∀ a b, s a b → EqvGen r a b) :
    ∀ {a b : α}, EqvGen s a b → EqvGen r a b := by
  intro a b h0
  induction h0 with
  | refl a => exact EqvGen.refl a
  | step hab => exact h _ _ hab
  | symm _ ih => exact EqvGen.symm ih
  | trans _ _ ih1 ih2 => exact EqvGen.trans ih1 ih2

theorem factor {α : Type u} {β : Type v} {r : α → α → Prop} {obs : α → β}
    (h : Invariant r obs) :
    ∀ {a b : α}, EqvGen r a b → obs a = obs b := by
  intro a b h0
  induction h0 with
  | refl a => rfl
  | step hab => exact h _ _ hab
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The observation lifted through the equivalence closure of `R`. -/
def liftEqvGen {α : Type u} {β : Type v} {R : α → α → Prop} (obs : α → β)
    (h : Invariant R obs) : Quot (EqvGen R) → β :=
  Quot.lift obs (fun _ _ hab => factor h hab)

/-- The quotient map induced by a pointwise implication into an equivalence
closure. -/
def quotientMapOf {α : Type u} {R S : α → α → Prop}
    (h : ∀ a b, R a b → EqvGen S a b) : Quot (EqvGen R) → Quot (EqvGen S) :=
  Quot.lift (fun a => Quot.mk (EqvGen S) a)
    (fun _ _ hab => Quot.sound (eqvGen_le (r := S) (s := R) h hab))

theorem eqvGen_eq {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    ∀ a b, EqvGen S a b ↔ EqvGen R a b := by
  intro a b
  constructor
  · exact eqvGen_le hSR
  · exact eqvGen_mono hRS

theorem eqvGen_eq_fun {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    EqvGen S = EqvGen R :=
  funext fun a => funext fun b => propext (eqvGen_eq hRS hSR a b)

theorem invariant_of_le {α : Type u} {β : Type v} {R S : α → α → Prop} {obs : α → β}
    (hSR : ∀ a b, S a b → EqvGen R a b) (h : Invariant R obs) :
    Invariant S obs := by
  intro a b hab
  exact factor h (hSR a b hab)

theorem factor_commutes {α : Type u} {β : Type v} {r : α → α → Prop}
    (obs : α → β) (h : Invariant r obs) (a : α) :
    liftEqvGen obs h (Quot.mk (EqvGen r) a) = obs a := rfl

theorem quotientMapOf_mk {α : Type u} {R S : α → α → Prop}
    (h : ∀ a b, R a b → EqvGen S a b) (a : α) :
    quotientMapOf h (Quot.mk (EqvGen R) a) = Quot.mk (EqvGen S) a := rfl

theorem quotientMapOf_inverse {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → EqvGen S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    (∀ q : Quot (EqvGen R),
      quotientMapOf hSR (quotientMapOf hRS q) = q) ∧
    (∀ q : Quot (EqvGen S),
      quotientMapOf hRS (quotientMapOf hSR q) = q) := by
  constructor
  · intro q
    refine Quot.ind (β := fun x =>
      quotientMapOf hSR (quotientMapOf hRS x) = x) (fun a => ?_) q
    rw [quotientMapOf_mk, quotientMapOf_mk]
  · intro q
    refine Quot.ind (β := fun x =>
      quotientMapOf hRS (quotientMapOf hSR x) = x) (fun a => ?_) q
    rw [quotientMapOf_mk, quotientMapOf_mk]

theorem liftEqvGen_agree_quotientMap {α : Type u} {β : Type v}
    {R S : α → α → Prop} {obs : α → β}
    (h : Invariant R obs)
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    ∀ q : Quot (EqvGen R),
      liftEqvGen obs (invariant_of_le hSR h)
        (quotientMapOf (fun a b hab => EqvGen.step (hRS a b hab)) q)
      = liftEqvGen obs h q := by
  intro q
  refine Quot.ind (β := fun x =>
    liftEqvGen obs (invariant_of_le hSR h)
      (quotientMapOf (fun a b hab => EqvGen.step (hRS a b hab)) x)
    = liftEqvGen obs h x) (fun a => ?_) q
  rw [quotientMapOf_mk, factor_commutes, factor_commutes]

namespace Witness

inductive Node : Type
  | n0 | n1 | n2 | n3

def R : Node → Node → Prop
  | .n0, .n1 => True
  | .n1, .n2 => True
  | .n3, .n3 => True
  | _, _ => False

def S : Node → Node → Prop
  | .n0, .n1 => True
  | .n1, .n2 => True
  | .n0, .n2 => True
  | .n3, .n3 => True
  | _, _ => False

def obs : Node → Bool
  | .n3 => false
  | _ => true

theorem eqvGen_0_2 : EqvGen R .n0 .n2 := by
  have h1 : EqvGen R .n0 .n1 := EqvGen.step True.intro
  have h2 : EqvGen R .n1 .n2 := EqvGen.step True.intro
  exact EqvGen.trans h1 h2

theorem le : ∀ a b, R a b → S a b := by
  intro a b h
  cases a <;> cases b <;> simp [R, S] at h ⊢

theorem S_edge_in_R : ∀ a b, S a b → EqvGen R a b := by
  intro a b h
  cases a <;> cases b <;> simp [S] at h
  · exact EqvGen.step True.intro
  · exact eqvGen_0_2
  · exact EqvGen.step True.intro
  · exact EqvGen.refl (R := R) .n3

theorem strict : S .n0 .n2 ∧ ¬ R .n0 .n2 := ⟨True.intro, fun h => h⟩

theorem eqvGen : ∀ a b, EqvGen S a b ↔ EqvGen R a b :=
  eqvGen_eq le S_edge_in_R

theorem eqvGen_fun : EqvGen S = EqvGen R :=
  eqvGen_eq_fun le S_edge_in_R

theorem invariant : Invariant R obs := by
  intro a b h
  cases a <;> cases b <;> simp [R, obs] at h ⊢

theorem invariant_S : Invariant S obs :=
  invariant_of_le S_edge_in_R invariant

theorem obs_nonconstant : obs .n0 ≠ obs .n3 := by decide

theorem disconnected : ¬ EqvGen R .n0 .n3 :=
  fun h => obs_nonconstant (factor invariant h)

theorem S_disconnected : ¬ EqvGen S .n0 .n3 :=
  fun h => obs_nonconstant (factor invariant_S h)

theorem factorization :
    (∀ a : Node,
      liftEqvGen obs invariant (Quot.mk (EqvGen R) a) = obs a) ∧
    (∀ a : Node,
      liftEqvGen obs invariant_S (Quot.mk (EqvGen S) a) = obs a) :=
  ⟨fun a => factor_commutes obs invariant a,
   fun a => factor_commutes obs invariant_S a⟩

end Witness

namespace EmptyInstance

def R : Bool → Bool → Prop := fun _ _ => False
def S : Bool → Bool → Prop := fun a b => a = b
def obs : Bool → Bool := fun b => b
theorem inv : Invariant R obs := fun _ _ h => h.elim

theorem le : ∀ a b, R a b → S a b :=
  fun _ _ h => h.elim

theorem S_edge_in_R : ∀ a b, S a b → EqvGen R a b := by
  intro a b h
  have hab : a = b := h
  rw [hab]
  exact EqvGen.refl b

theorem strict : S false false ∧ ¬ R false false := ⟨rfl, fun h => h⟩

theorem obs_nonconstant : obs true ≠ obs false := by decide

theorem separated : ¬ EqvGen R true false := by
  intro h
  have h' := factor inv h
  simp [obs] at h'

theorem factorization :
    ∀ a : Bool, liftEqvGen obs inv (Quot.mk (EqvGen R) a) = obs a :=
  fun a => factor_commutes obs inv a

end EmptyInstance

end Transport.SCLocalization
