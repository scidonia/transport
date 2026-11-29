import Transport.Mltt.Step

/-!
# Conversion-aware stepping and typing

`StepConv` extends head reduction `Step` with argument-position reduction and
the nullary iota contraction

```text
appArg :    u -> u'  =>  f u -> f u'
caseIota :  branch brs c = some br  =>  case I n (roll I c args) C brs -> br
```

Its head constructors are the `Step` rules, reused through the `ofStep`
embedding rather than copied.  The argument rule steps a redex not in the
function position, so the two applications have result types `subst0 u B` and
`subst0 u' B`; a dependent codomain makes those syntactically different and
same-type subject reduction is not available.  The iota rule is not `Simple`,
so `stepConv_hasType_conv` has no typing case for it.

`ConvFull` is the equivalence closure of `StepConv`, and `HasTypeConv` is
typing up to `ConvFull`.

`stepConv_hasType_conv` is subject reduction up to conversion.  The `appArg`
case needs conversion congruence under substituting an argument into a fixed
codomain family, `ConvFull (subst0 u B) (subst0 u' B)`.  That congruence is
the isolated obligation the conversion-aware design leaves open, so it is
carried as the explicit `hsub` hypothesis and is not derived here.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst

/-- `StepConv` is `Step` plus argument-position reduction and the nullary
`case`/`roll` iota contraction.  The head rules are reused through `ofStep`;
`appArg` steps the argument of an application; `caseIota` selects the branch
of a constructor with no fields. -/
inductive StepConv : Tm → Tm → Prop
  | ofStep {t t' : Tm} : Step t t' → StepConv t t'
  | appArg (f u u' : Tm) : StepConv u u' → StepConv (.app f u) (.app f u')
  | caseIota (I n c : Nat) (args : List Tm) (C : Tm) (brs : List Tm) (br : Tm) :
      Tm.branch brs c = some br →
      StepConv (.case I n (.roll I c args) C brs) br

/-- Convertibility for `StepConv`: its symmetric-transitive closure. -/
inductive ConvFull : Tm → Tm → Prop
  | refl (t : Tm) : ConvFull t t
  | step {t t' : Tm} : StepConv t t' → ConvFull t t'
  | symm {t t' : Tm} : ConvFull t t' → ConvFull t' t
  | trans {t u v : Tm} : ConvFull t u → ConvFull u v → ConvFull t v

theorem convFull_refl (t : Tm) : ConvFull t t :=
  ConvFull.refl t

theorem convFull_symm {t t' : Tm} (h : ConvFull t t') : ConvFull t' t :=
  ConvFull.symm h

theorem convFull_trans {t u v : Tm} (h₁ : ConvFull t u) (h₂ : ConvFull u v) :
    ConvFull t v :=
  ConvFull.trans h₁ h₂

/-- `ConvFull` is an equivalence relation on terms. -/
theorem convFull_equivalence : Equivalence ConvFull :=
  ⟨convFull_refl, fun h => convFull_symm h, fun h₁ h₂ => convFull_trans h₁ h₂⟩

/-- Typing up to `ConvFull`.  `ofHasType` embeds ordinary typing, `conv`
changes the type along a conversion, and `app` eliminates a `pi` at a
converted argument type, producing the substituted codomain. -/
inductive HasTypeConv (env : Env) : Ctx → Tm → Tm → Prop
  | ofHasType {Γ : Ctx} {t A : Tm} :
      HasType env Γ t A → HasTypeConv env Γ t A
  | conv {Γ : Ctx} {t A A' : Tm} :
      HasTypeConv env Γ t A' → ConvFull A A' → HasTypeConv env Γ t A
  | app {Γ : Ctx} {f u A B : Tm} :
      HasTypeConv env Γ f (.pi A B) → HasTypeConv env Γ u A →
      HasTypeConv env Γ (.app f u) (Tm.subst0 u B)

/-- Conversion-aware subject reduction.  A head step keeps the type exactly,
through `step_preserves_hasType`.  An argument step changes `subst0 u B` to
`subst0 u' B`, so the reduct is typed up to the conversion `hsub` supplies;
the theorem takes that conversion as a hypothesis rather than proving it. -/
theorem stepConv_hasType_conv {env : Env} {Γ : Ctx} {t t' A : Tm}
    (h : StepConv t t') (hs : Simple t) (ht : HasType env Γ t A)
    (hsub : ∀ {u u' B}, StepConv u u' →
      ConvFull (.subst0 u B) (.subst0 u' B)) :
    ∃ A', HasTypeConv env Γ t' A' ∧ ConvFull A A' := by
  -- The induction hypothesis must apply at the argument's type, which differs
  -- from the application's result type, so keep the type universally
  -- quantified inside the induction.
  have aux : ∀ (t t' : Tm), StepConv t t' → ∀ (A : Tm), Simple t →
      HasType env Γ t A →
      ∃ A', HasTypeConv env Γ t' A' ∧ ConvFull A A' := by
    intro t t' h
    induction h with
    | ofStep hstep =>
        intro A hs ht
        exact ⟨A, HasTypeConv.ofHasType (step_preserves_hasType hstep hs ht),
          ConvFull.refl A⟩
    | appArg f u u' hrec ih =>
        intro A hs ht
        cases hs with
        | app _hsf hsu =>
            cases ht with
            | app _ _ _ A0 B hf hu =>
                obtain ⟨A'', hu'', hconv⟩ := ih A0 hsu hu
                exact ⟨Tm.subst0 u' B,
                  HasTypeConv.app (HasTypeConv.ofHasType hf)
                    (HasTypeConv.conv hu'' hconv),
                  hsub hrec⟩
    | caseIota I n c args C brs br _hbr =>
        intro A hs _
        -- `Simple` has no constructor for a `case` term.
        cases hs
  exact aux t t' h A hs ht

end Transport.Mltt
