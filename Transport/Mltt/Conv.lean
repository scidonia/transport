import Transport.Mltt.Step

/-!
# Multi-step reduction and convertibility

`StepStar` is the reflexive-transitive closure of the head-step relation `Step`,
and `Conv` is its symmetric-transitive closure, i.e. the equivalence closure.

Typing preservation lifts along a whole `StepStar` chain, because every single
step preserves typing on the `Simple` fragment and a step keeps a term inside
that fragment.  `Conv` is only an equivalence relation here: `HasType` has no
conversion rule, so convertibility of two terms says nothing about their types
and no such claim is made.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst

/-! ## The simple fragment is closed under substitution -/

/-- Substituting simple terms into a simple term stays simple. -/
theorem simple_subst {t : Tm} (hs : Simple t) :
    ∀ {σ : Nat → Tm}, (∀ x, Simple (σ x)) → Simple (Tm.subst σ t) := by
  induction hs with
  | var x => intro σ hσ; simpa [Tm.subst] using hσ x
  | sort i => intro σ _; simpa [Tm.subst] using Simple.sort i
  | pi hA hB ihA ihB =>
      intro σ hσ
      simpa [Tm.subst] using Simple.pi (ihA hσ) (ihB (Simple.upSub hσ))
  | lam hA ht ihA iht =>
      intro σ hσ
      simpa [Tm.subst] using Simple.lam (ihA hσ) (iht (Simple.upSub hσ))
  | app ht hu iht ihu =>
      intro σ hσ
      simpa [Tm.subst] using Simple.app (iht hσ) (ihu hσ)

/-- `subst0` keeps the simple fragment when both the argument and the body do. -/
theorem simple_subst0 {u t : Tm} (hu : Simple u) (ht : Simple t) :
    Simple (Tm.subst0 u t) := by
  unfold Tm.subst0
  refine simple_subst ht ?_
  intro x
  cases x with
  | zero => exact hu
  | succ y => exact Simple.var y

/-- A head step keeps a term inside the simple fragment. -/
theorem step_preserves_simple {t t' : Tm} (h : Step t t') (hs : Simple t) :
    Simple t' := by
  revert hs
  induction h with
  | beta A body arg =>
      intro hs
      cases hs with
      | app hlam harg =>
          cases hlam with
          | lam _ hbody => exact simple_subst0 harg hbody
  | piB A B B' _ ih =>
      intro hs
      cases hs with
      | pi hA hB => exact Simple.pi hA (ih hB)
  | lam A body body' _ ih =>
      intro hs
      cases hs with
      | lam hA hbody => exact Simple.lam hA (ih hbody)
  | app f f' arg _ ih =>
      intro hs
      cases hs with
      | app hf harg => exact Simple.app (ih hf) harg

/-! ## Multi-step reduction -/

/-- The reflexive-transitive closure of `Step`. -/
inductive StepStar : Tm → Tm → Prop
  | refl (t : Tm) : StepStar t t
  | step {t u v : Tm} : Step t u → StepStar u v → StepStar t v

/-- Every head step preserves typing on the simple fragment, and every head
step keeps a term inside that fragment, so a `StepStar` chain preserves typing
too. -/
theorem stepStar_preserves_hasType {env : Env} {Γ : Ctx} {t t' A : Tm}
    (h : StepStar t t') (hs : Simple t) (ht : HasType env Γ t A) :
    HasType env Γ t' A := by
  revert hs ht
  induction h with
  | refl s =>
      intro _ ht
      exact ht
  | step h1 _ ih =>
      intro hs ht
      exact ih (step_preserves_simple h1 hs) (step_preserves_hasType h1 hs ht)

/-! ## Convertibility -/

/-- Convertibility: the symmetric-transitive closure of `Step`. -/
inductive Conv : Tm → Tm → Prop
  | refl (t : Tm) : Conv t t
  | step {t t' : Tm} : Step t t' → Conv t t'
  | symm {t t' : Tm} : Conv t t' → Conv t' t
  | trans {t u v : Tm} : Conv t u → Conv u v → Conv t v

theorem conv_refl (t : Tm) : Conv t t :=
  Conv.refl t

theorem conv_symm {t t' : Tm} (h : Conv t t') : Conv t' t :=
  Conv.symm h

theorem conv_trans {t u v : Tm} (h₁ : Conv t u) (h₂ : Conv u v) : Conv t v :=
  Conv.trans h₁ h₂

/-- `Conv` is an equivalence relation on terms. -/
theorem conv_equivalence : Equivalence Conv :=
  ⟨conv_refl, fun h => conv_symm h, fun h₁ h₂ => conv_trans h₁ h₂⟩

/-- Every head step is a conversion. -/
theorem step_conv {t t' : Tm} (h : Step t t') : Conv t t' :=
  Conv.step h

/-- Every reduction chain is a conversion. -/
theorem stepStar_conv {t t' : Tm} (h : StepStar t t') : Conv t t' := by
  induction h with
  | refl s => exact Conv.refl s
  | step h1 _ ih => exact Conv.trans (Conv.step h1) ih

/-! ## Non-vacuity

No step leaves a variable, so a variable reaches only itself by a chain; the
closure is therefore not the universal relation.  In the other direction the
beta instance supplies a real step between distinct terms, which also exercises
the typing theorem on a chain that is not the reflexive one. -/

/-- No head step starts at a variable. -/
theorem not_step_var (x : Nat) (t' : Tm) : ¬ Step (.var x) t' := by
  intro h
  cases h

/-- A `StepStar` chain out of a variable ends at that same variable. -/
theorem stepStar_var_eq {t t' : Tm} {x : Nat} (h : StepStar t t')
    (ht : t = .var x) : t' = .var x := by
  revert ht
  induction h with
  | refl s => exact fun ht => ht
  | step h1 _ _ =>
      intro ht
      rw [ht] at h1
      exact absurd h1 (not_step_var x _)

/-- Distinct variables are not related by a reduction chain. -/
theorem not_stepStar_var_ne {x y : Nat} (hxy : x ≠ y) :
    ¬ StepStar (.var x) (.var y) := by
  intro hs
  have h : Tm.var y = Tm.var x := stepStar_var_eq hs rfl
  exact hxy (Tm.var.inj h).symm

open Transport.Orbit

/-- The typing theorem applied to a genuine one-step chain of the beta
instance: the `Simple` premise is supplied at the step and the endpoints are
distinct. -/
theorem stepStar_preserves_hasType_witness :
    HasType [] [] BetaInstance.identityTm (.pi (.sort 0) (.sort 0)) :=
  stepStar_preserves_hasType
    (StepStar.step step_redexUnderBinder (StepStar.refl BetaInstance.identityTm))
    simple_redexUnderBinder BetaInstance.hasType_redexUnderBinder

/-- A non-reflexive chain with distinct endpoints. -/
theorem stepStar_witness :
    StepStar BetaInstance.redexUnderBinder BetaInstance.identityTm ∧
      BetaInstance.redexUnderBinder ≠ BetaInstance.identityTm :=
  ⟨StepStar.step step_redexUnderBinder (StepStar.refl _),
    BetaInstance.redex_ne_identity⟩

/-- `Conv` relates distinct terms, in both directions. -/
theorem conv_witness :
    Conv BetaInstance.redexUnderBinder BetaInstance.identityTm ∧
      Conv BetaInstance.identityTm BetaInstance.redexUnderBinder ∧
      BetaInstance.redexUnderBinder ≠ BetaInstance.identityTm :=
  ⟨Conv.step step_redexUnderBinder, conv_symm (Conv.step step_redexUnderBinder),
    BetaInstance.redex_ne_identity⟩

end Transport.Mltt
