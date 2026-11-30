import Transport.Mltt.StepDep

/-!
# Closure relations for dependent head reduction

`Transport.Mltt.StepDep` defines `StepDep env`, the head-only reduction
relation with the `iota` and `beta` rules and no congruence rules.  Reduction
under an application argument or a `case` scrutinee is supplied here as the
compatible closure `StepDepCtx env`, whose `appArg` and `caseScrut`
constructors lift the relation into a term's subpositions.

The reflexive-transitive closure `StepDepStar env` and the equivalence closure
`StepDepConv env` are taken over `StepDepCtx`, the one-step relation that
already permits reduction in context.  Closing over the head relation alone
would not let a contextual step such as

```text
u -> u'  =>  f u -> f u'
```

be replayed, since `StepDep` has no application congruence rule; the closure
must extend `StepDepCtx`.  This mirrors `Transport.Mltt.StepConv`/`ConvFull`,
where the closure is taken over the compatible relation rather than over the
head relation.  `StepDepStar.ofStep` and `StepDepConv.ofStep` embed the head
relation into each closure.
-/

namespace Transport.Mltt.Dependent

/-- Compatible (contextual) closure of `StepDep`: a head step, reduction under
an application's argument, or reduction of a `case` scrutinee. -/
inductive StepDepCtx (env : Env) : Tm → Tm → Prop
  | ofStep {t t' : Tm} : StepDep env t t' → StepDepCtx env t t'
  | appArg {f u u' : Tm} : StepDepCtx env u u' →
      StepDepCtx env (.app f u) (.app f u')
  | caseScrut {I n : Nat} {s s' C : Tm} {brs : List Tm} :
      StepDepCtx env s s' →
      StepDepCtx env (.case I n s C brs) (.case I n s' C brs)

/-- Reflexive-transitive closure of the contextual step relation
`StepDepCtx`. -/
inductive StepDepStar (env : Env) : Tm → Tm → Prop
  | refl (t : Tm) : StepDepStar env t t
  | step {t t' : Tm} : StepDepCtx env t t' → StepDepStar env t t'
  | trans {t u v : Tm} : StepDepStar env t u → StepDepStar env u v →
      StepDepStar env t v

/-- Equivalence closure of the contextual step relation `StepDepCtx`. -/
inductive StepDepConv (env : Env) : Tm → Tm → Prop
  | refl (t : Tm) : StepDepConv env t t
  | step {t t' : Tm} : StepDepCtx env t t' → StepDepConv env t t'
  | symm {t t' : Tm} : StepDepConv env t t' → StepDepConv env t' t
  | trans {t u v : Tm} : StepDepConv env t u → StepDepConv env u v →
      StepDepConv env t v

/-! ## Embedding the head relation -/

/-- A head step is a reflexive-transitive step. -/
theorem StepDepStar.ofStep {env : Env} {t t' : Tm} (h : StepDep env t t') :
    StepDepStar env t t' :=
  .step (.ofStep h)

/-- A head step is a conversion. -/
theorem StepDepConv.ofStep {env : Env} {t t' : Tm} (h : StepDep env t t') :
    StepDepConv env t t' :=
  .step (.ofStep h)

/-! ## Reflexive-transitive closure -/

/-- Appending one contextual step at the end of a reflexive-transitive chain. -/
theorem StepDepStar.tail {env : Env} {t u v : Tm} (h : StepDepStar env t u)
    (h' : StepDepCtx env u v) : StepDepStar env t v :=
  match h with
  | .refl _ => .step h'
  | .step s => .trans (.step s) (.step h')
  | .trans h₁ h₂ => .trans h₁ (h₂.tail h')

/-- Every reflexive-transitive step chain is a conversion. -/
theorem StepDepStar.toConv {env : Env} {t u : Tm} (h : StepDepStar env t u) :
    StepDepConv env t u :=
  match h with
  | .refl _ => .refl t
  | .step s => .step s
  | .trans h₁ h₂ => .trans h₁.toConv h₂.toConv

/-! ## Contextual closure -/

/-- A contextual step is a reflexive-transitive step. -/
theorem StepDepCtx.toStar {env : Env} {t t' : Tm} (h : StepDepCtx env t t') :
    StepDepStar env t t' :=
  .step h

/-- A contextual step is a conversion. -/
theorem StepDepCtx.toConv {env : Env} {t t' : Tm} (h : StepDepCtx env t t') :
    StepDepConv env t t' :=
  .step h

end Transport.Mltt.Dependent
