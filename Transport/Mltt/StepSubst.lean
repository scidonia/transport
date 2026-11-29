import Transport.Mltt.Step
import Transport.Mltt.Conv

/-!
# Substituting into a head step and a reduction chain

`step_subst` pushes one substitution through a head step: if `t` steps to `t'`
and `t` lies in the simple fragment, then `Tm.subst σ t` steps to
`Tm.subst σ t'` under the same substitution on both sides.

The `Simple` hypothesis supplies the fragment membership of the stepped
subterm that the `piB`, `lam`, and `app` cases recurse on.  The `beta` case
needs nothing beyond substitution algebra: it is the composition identity
`Tm.subst σ (Tm.subst0 u B) = Tm.subst0 (Tm.subst σ u) (Tm.subst (Tm.upSub σ) B)`.

`stepStar_subst` lifts the single step to a `StepStar` chain.  The same `Simple`
premise starts the chain, and `step_preserves_simple` keeps the source of every
later step inside the fragment, so the induction never has to prove fragment
membership from scratch.

Only `Step`'s own rules are involved.  The dependent `pi` domain rule is not a
`Step` rule (it is not typing-preserving in this calculus), so no case has to
retype a codomain under a syntactically different domain.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst

/-- A head step survives substitution, provided the source term is simple.
The substitution is the same on the two sides; under a binder it is lifted by
`Tm.upSub`, as the recursive cases of `Step` demand. -/
theorem step_subst {t t' : Tm} (h : Step t t') (hs : Simple t) (σ : Nat → Tm) :
    Step (Tm.subst σ t) (Tm.subst σ t') := by
  revert hs
  induction h generalizing σ with
  | beta A body arg =>
      intro _hs
      rw [subst_subst0]
      simpa only [Tm.subst] using
        Step.beta (Tm.subst σ A) (Tm.subst (Tm.upSub σ) body) (Tm.subst σ arg)
  | piB A B B' _hstep ih =>
      intro hs
      cases hs with
      | pi _hA hB =>
          simpa only [Tm.subst] using
            Step.piB (Tm.subst σ A) (Tm.subst (Tm.upSub σ) B)
              (Tm.subst (Tm.upSub σ) B') (ih (Tm.upSub σ) hB)
  | lam A body body' _hstep ih =>
      intro hs
      cases hs with
      | lam _hA hbody =>
          simpa only [Tm.subst] using
            Step.lam (Tm.subst σ A) (Tm.subst (Tm.upSub σ) body)
              (Tm.subst (Tm.upSub σ) body') (ih (Tm.upSub σ) hbody)
  | app f f' u _hstep ih =>
      intro hs
      cases hs with
      | app hf _hu =>
          simpa only [Tm.subst] using
            Step.app (Tm.subst σ f) (Tm.subst σ f') (Tm.subst σ u) (ih σ hf)

/-- A reduction chain survives substitution, provided its source is simple.
Every step of the chain keeps its own source simple, so `step_subst` applies at
each position with the same `σ`. -/
theorem stepStar_subst {t t' : Tm} (h : StepStar t t') (hs : Simple t)
    (σ : Nat → Tm) :
    StepStar (Tm.subst σ t) (Tm.subst σ t') := by
  revert hs
  induction h with
  | refl u =>
      intro _hs
      exact StepStar.refl (Tm.subst σ u)
  | step hstep hrest ih =>
      intro hs
      exact StepStar.step (step_subst hstep hs σ)
        (ih (step_preserves_simple hstep hs))

end Transport.Mltt
