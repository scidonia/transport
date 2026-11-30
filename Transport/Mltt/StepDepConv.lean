import Transport.Mltt.StepDep

/-!
# Closure relations for dependent head reduction

`Transport.Mltt.StepDep` defines `StepDep env`, the head-only reduction
relation with the `iota` and `beta` rules and no congruence rules.  Reduction
under an application's function or argument, or a `case` scrutinee, is supplied
here as the compatible closure `StepDepCtx env`, whose `appFun`, `appArg` and
`caseScrut` constructors lift the relation into a term's subpositions.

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

`StepDepConv` is also a congruence for every term former: `pi`, `lam`, `app`,
`fix`, `ind`, `roll` and `case` each have a constructor, and the two list
positions (`ind`/`roll` arguments and `case` branches) are lifted pointwise by
the mutually defined `StepDepConvList`.  The equivalence constructors and the
contextual embedding are kept alongside.

The `app` congruence closes the substitution obligation of a dependent
function application: `StepDepConv.subst0` substitutes convertible arguments
into a fixed family by a beta-preimage argument.  The application
`app (lam (sort 0) B) u` beta-reduces to `subst0 u B`, the `app` congruence
moves its argument position to `u'`, and `app (lam (sort 0) B) u'`
beta-reduces to `subst0 u' B`; the two beta steps sit on the two ends of one
congruence step.  No induction on `B` is needed.
-/

namespace Transport.Mltt.Dependent

/-- Compatible (contextual) closure of `StepDep`: a head step, reduction under
an application's function or argument, or reduction of a `case` scrutinee. -/
inductive StepDepCtx (env : Env) : Tm → Tm → Prop
  | ofStep {t t' : Tm} : StepDep env t t' → StepDepCtx env t t'
  | appFun {f f' u : Tm} : StepDepCtx env f f' →
      StepDepCtx env (.app f u) (.app f' u)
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

/-! ## Conversion and pointwise list congruence -/

/-! `StepDepConv` and `StepDepConvList` are mutually defined: the former lifts
the latter over `ind`/`roll` arguments and `case` branches, and the latter is
built from the former position by position.  A nested container such as
`List.Forall2 (StepDepConv env)` cannot serve as the premise directly — the
kernel rejects the occurrence of the relation inside a function-typed parameter
of a plain definition as non-strictly-positive, and this toolchain's core has no
inductive `List.Forall₂` to nest through regardless. -/
mutual
/-- Equivalence closure of the contextual step relation `StepDepCtx`, and a
congruence for every term former. -/
inductive StepDepConv (env : Env) : Tm → Tm → Prop
  | refl (t : Tm) : StepDepConv env t t
  | step {t t' : Tm} : StepDepCtx env t t' → StepDepConv env t t'
  | symm {t t' : Tm} : StepDepConv env t t' → StepDepConv env t' t
  | trans {t u v : Tm} : StepDepConv env t u → StepDepConv env u v →
      StepDepConv env t v
  | pi {A A' B B' : Tm} : StepDepConv env A A' → StepDepConv env B B' →
      StepDepConv env (.pi A B) (.pi A' B')
  | lam {A A' t t' : Tm} : StepDepConv env A A' → StepDepConv env t t' →
      StepDepConv env (.lam A t) (.lam A' t')
  | app {f f' u u' : Tm} : StepDepConv env f f' → StepDepConv env u u' →
      StepDepConv env (.app f u) (.app f' u')
  | fix {A A' t t' : Tm} : StepDepConv env A A' → StepDepConv env t t' →
      StepDepConv env (.fix A t) (.fix A' t')
  | ind {I : Nat} {args args' : List Tm} :
      StepDepConvList env args args' →
      StepDepConv env (.ind I args) (.ind I args')
  | roll {I c : Nat} {args args' : List Tm} :
      StepDepConvList env args args' →
      StepDepConv env (.roll I c args) (.roll I c args')
  | case {I n : Nat} {scrut scrut' C C' : Tm} {brs brs' : List Tm} :
      StepDepConv env scrut scrut' → StepDepConv env C C' →
      StepDepConvList env brs brs' →
      StepDepConv env (.case I n scrut C brs) (.case I n scrut' C' brs')

/-- Pointwise congruence on lists of terms: the arguments of `ind` and `roll`
and the branches of a `case` are compared position by position. -/
inductive StepDepConvList (env : Env) : List Tm → List Tm → Prop
  | nil : StepDepConvList env [] []
  | cons {t t' : Tm} {ts ts' : List Tm} :
      StepDepConv env t t' → StepDepConvList env ts ts' →
      StepDepConvList env (t :: ts) (t' :: ts')
end

/-! ## Embedding the head relation -/

/-- A head step is a reflexive-transitive step. -/
theorem StepDepStar.ofStep {env : Env} {t t' : Tm} (h : StepDep env t t') :
    StepDepStar env t t' :=
  .step (.ofStep h)

/-- A head step is a conversion. -/
theorem StepDepConv.ofStep {env : Env} {t t' : Tm} (h : StepDep env t t') :
    StepDepConv env t t' :=
  .step (.ofStep h)

/-! ## Congruence

The substitution congruence needed by the `appArg`/dependent-application
boundary is discharged by a beta preimage, exactly as for `ConvFull` in
`Transport.Mltt.ConvSubst0`: the argument moves inside one application family
by `StepDepConv.app`, and the two sides are beta-reducts of that family.  The
`case` constructor's list position is not reached; only `app` is needed.
-/

/-- Substituting convertible arguments into a fixed family gives convertible
terms. -/
theorem StepDepConv.subst0 {env : Env} {u u' B : Tm}
    (h : StepDepConv env u u') :
    StepDepConv env (Tm.subst0 u B) (Tm.subst0 u' B) := by
  -- Both substituted terms are beta-reducts of one shared application family,
  -- and the `app` congruence steps that family's argument.
  have h₁ : StepDepConv env (.app (.lam (.sort 0) B) u) (Tm.subst0 u B) :=
    StepDepConv.ofStep (StepDep.beta (.sort 0) B u)
  have h₂ : StepDepConv env (.app (.lam (.sort 0) B) u)
      (.app (.lam (.sort 0) B) u') :=
    StepDepConv.app (StepDepConv.refl (.lam (.sort 0) B)) h
  have h₃ : StepDepConv env (.app (.lam (.sort 0) B) u') (Tm.subst0 u' B) :=
    StepDepConv.ofStep (StepDep.beta (.sort 0) B u')
  exact StepDepConv.trans (StepDepConv.symm h₁)
    (StepDepConv.trans h₂ h₃)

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
