import Transport.Orbit

/-!
# Head-step reduction and typing preservation

`Step` is the single-step reduction relation of the MLTT core restricted to
head positions that preserve typing.  The beta rule contracts the outermost
redex, the `lam` and `app` rules step in the function position without
changing the surrounding type, and `piB` steps the codomain of a `pi` while its
domain stays fixed.

The dependent domain rule — replacing `A` by `A'` in `pi A B` — is absent on
purpose.  `HasType.pi` types the codomain `B` under the *old* domain
(`ctxExtend Γ A`), and this calculus has no conversion rule, so the codomain
would have to be retyped under the syntactically different `A'`.  Typing is
keyed on the syntax of the context, so that is not derivable.

`Simple` excludes `ind`, `roll`, and `case`, so the typing rule for every
constructor of `Step` is pure lambda calculus plus the fixed-domain `pi` rule.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst

/-- One head step.  The dependent `pi` domain rule is excluded because it is
not typing-preserving in this calculus; see the module documentation. -/
inductive Step : Tm → Tm → Prop
  | beta (A body arg : Tm) :
      Step (.app (.lam A body) arg) (Tm.subst0 arg body)
  | piB (A B B' : Tm) : Step B B' → Step (.pi A B) (.pi A B')
  | lam (A t t' : Tm) : Step t t' → Step (.lam A t) (.lam A t')
  | app (t t' u : Tm) : Step t t' → Step (.app t u) (.app t' u)

/-- Every head step preserves typing on the simple fragment. -/
theorem step_preserves_hasType {env : Env} {Γ : Ctx} {t t' A : Tm}
    (h : Step t t') (hs : Simple t) (ht : HasType env Γ t A) :
    HasType env Γ t' A := by
  revert hs ht
  induction h generalizing Γ A with
  | beta A0 body arg =>
      intro hs ht
      simpa [Transport.Mltt.Beta.beta] using
        Transport.Mltt.Beta.beta_preserves_hasType ht hs
  | piB A0 B B' _ ih =>
      intro hs ht
      cases hs with
      | pi _ hsB =>
          cases ht with
          | pi _ _ _ i j hA hB =>
              exact HasType.pi Γ A0 B' i j hA
                (ih (Γ := ctxExtend Γ A0) (A := .sort j) hsB hB)
  | lam A0 t t' _ ih =>
      intro hs ht
      cases hs with
      | lam _ hst =>
          cases ht with
          | lam _ _ _ B i hA htB =>
              exact HasType.lam Γ A0 t' B i hA
                (ih (Γ := ctxExtend Γ A0) (A := B) hst htB)
  | app t t' u _ ih =>
      intro hs ht
      cases hs with
      | app hst _ =>
          cases ht with
          | app _ _ _ A1 B1 hf hu =>
              exact HasType.app Γ t' u A1 B1
                (ih (Γ := Γ) (A := .pi A1 B1) hst hf) hu

/-! ## A typed term that only the binder step contracts

`redexUnderBinder` is the typed term `λx. (λy. y) x`; its redex sits under the
outer binder, so the outermost-beta contraction `beta` fixes it.  The `lam`
rule reaches `identityTm`, and `step_preserves_hasType` types the result. -/

open Transport.Orbit

/-- The binder step contracts the redex beneath the outer lambda. -/
theorem step_redexUnderBinder :
    Step BetaInstance.redexUnderBinder BetaInstance.identityTm := by
  have h : Step (.app (.lam (.sort 0) (.var 0)) (.var 0))
      (Tm.subst0 (.var 0) (.var 0)) :=
    Step.beta (.sort 0) (.var 0) (.var 0)
  simpa [BetaInstance.redexUnderBinder, BetaInstance.identityTm,
    Tm.subst0, Tm.subst] using
    (Step.lam (.sort 0) (.app (.lam (.sort 0) (.var 0)) (.var 0))
      (Tm.subst0 (.var 0) (.var 0)) h)

theorem simple_redexUnderBinder : Simple BetaInstance.redexUnderBinder := by
  have h : Simple (.lam (.sort 0) (.app (.lam (.sort 0) (.var 0)) (.var 0))) :=
    Simple.lam (Simple.sort 0)
      (Simple.app (Simple.lam (Simple.sort 0) (Simple.var 0)) (Simple.var 0))
  simpa [BetaInstance.redexUnderBinder] using h

/-- `step_preserves_hasType` applied to the binder step, rather than to the
outermost-beta contraction, which is the identity on this term. -/
theorem step_preserves_hasType_witness :
    HasType [] [] BetaInstance.identityTm (.pi (.sort 0) (.sort 0)) :=
  step_preserves_hasType step_redexUnderBinder simple_redexUnderBinder
    BetaInstance.hasType_redexUnderBinder

/-- The outermost-beta contraction cannot reach `identityTm` from
`redexUnderBinder`; the `lam` rule is what contracts the inner redex. -/
theorem beta_cannot_reach_identity :
    Transport.Mltt.Beta.beta BetaInstance.redexUnderBinder =
        BetaInstance.redexUnderBinder ∧
      BetaInstance.redexUnderBinder ≠ BetaInstance.identityTm :=
  ⟨BetaInstance.beta_fixed_redex, BetaInstance.redex_ne_identity⟩

/-- The witness in one statement: a typed term, its typed binder-step reduct,
and the outermost-beta fixed point that this step refutes. -/
theorem step_witness :
    HasType [] [] BetaInstance.redexUnderBinder (.pi (.sort 0) (.sort 0)) ∧
      HasType [] [] BetaInstance.identityTm (.pi (.sort 0) (.sort 0)) ∧
      Step BetaInstance.redexUnderBinder BetaInstance.identityTm ∧
      Transport.Mltt.Beta.beta BetaInstance.redexUnderBinder =
        BetaInstance.redexUnderBinder :=
  ⟨BetaInstance.hasType_redexUnderBinder, step_preserves_hasType_witness,
    step_redexUnderBinder, BetaInstance.beta_fixed_redex⟩

end Transport.Mltt
