import Transport.Mltt.StepConv

/-!
# Substitution of convertible arguments into a type family

`StepConv` steps an argument in place and `ConvFull` is its equivalence closure.
Substituting a stepped argument into a fixed family `B` gives two terms that
`ConvFull` identifies, even though the family's substitution positions may be
outside the argument position that `appArg` reaches directly.

The comparison is routed through beta.  For any body `B`, the application
`app (lam (sort 0) B) u` beta-steps to `subst0 u B`, and `appArg` steps the
argument of that same application from `u` to `u'`.  The two beta steps sit on
the two ends of one `appArg` step, so the substituted terms are convertible.

This supplies the `hsub` obligation of `stepConv_hasType_conv` for the
committed `ConvFull`; no extra conversion rule is needed.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst

/-- Substituting convertible arguments into a fixed family gives convertible
terms. -/
theorem stepConv_subst0 {u u' B : Tm} (h : StepConv u u') :
    ConvFull (Tm.subst0 u B) (Tm.subst0 u' B) := by
  -- Both substituted terms are beta-reducts of one shared application family.
  have h₁ : StepConv (.app (.lam (.sort 0) B) u) (Tm.subst0 u B) :=
    StepConv.ofStep (Step.beta (.sort 0) B u)
  have h₂ : StepConv (.app (.lam (.sort 0) B) u) (.app (.lam (.sort 0) B) u') :=
    StepConv.appArg (.lam (.sort 0) B) u u' h
  have h₃ : StepConv (.app (.lam (.sort 0) B) u') (Tm.subst0 u' B) :=
    StepConv.ofStep (Step.beta (.sort 0) B u')
  exact ConvFull.trans
    (ConvFull.trans (ConvFull.symm (ConvFull.step h₁)) (ConvFull.step h₂))
    (ConvFull.step h₃)

/-- Conversion-aware subject reduction with the substitution obligation
discharged, so the `hsub` hypothesis of `stepConv_hasType_conv` is no longer
needed. -/
theorem stepConv_hasType_conv_closed {env : Env} {Γ : Ctx} {t t' A : Tm}
    (h : StepConv t t') (hs : Simple t) (ht : HasType env Γ t A) :
    ∃ A', HasTypeConv env Γ t' A' ∧ ConvFull A A' :=
  stepConv_hasType_conv h hs ht (fun h => stepConv_subst0 h)

end Transport.Mltt
