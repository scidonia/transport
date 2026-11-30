import Transport.Mltt.HasTypeDepSubst

set_option linter.deprecated false

/-!
# Beta contraction preserves dependent typing

`HasTypeDep.app` types `.app t u` at `Tm.subst0 u B` whenever `t` has the
Π-type `.pi A B` and `u` has type `A`.  This file proves that an application
whose function is a lambda contracts without changing its type: typing the
lambda supplies the body's typing under the extended context, and the general
substitution theorem transports it back along the context morphism that
replaces the newest variable by the argument.

The environment invariants consumed by the general substitution theorem —
`WellFormedEnv`, `WellFormedEnvFull`, `EnvIndexArity`, and
`EnvBranchOrdered` — are not facts that a `HasTypeDep` derivation records: the
variable, sort, Π, λ, and application rules do not inspect the environment at
all, so no derivation constrains it.  They are stated as premises here, as
they are in `Transport.Mltt.HasTypeDepSubst`.
-/

namespace Transport.Mltt.BetaDep

open Transport.Mltt
open Transport.Mltt.Dependent
open Transport.Mltt.Scoped
open Transport.Mltt.Subst

/-- The substitution a beta contraction performs: the argument for the newest
variable and the older variables shifted down by one. -/
def betaSub (u : Tm) : Nat → Tm
  | 0 => u
  | n + 1 => Tm.var n

/-- `betaSub` is exactly the substitution `subst0` performs. -/
theorem subst_betaSub (u t : Tm) :
    Tm.subst (betaSub u) t = Tm.subst0 u t := rfl

/-- Inverting an application typing: the function is typed at a Π-type, the
argument at its domain, and the result type is the codomain substituted with
the argument. -/
theorem appDep_inv {env : Env} {Γ : Ctx} {f arg B : Tm}
    (h : HasTypeDep env Γ (.app f arg) B) :
    ∃ (A B0 : Tm), HasTypeDep env Γ f (.pi A B0) ∧
      HasTypeDep env Γ arg A ∧ B = Tm.subst0 arg B0 := by
  cases h with
  | app Γ' f' arg' A' B' hf hu =>
      exact ⟨A', B', hf, hu, rfl⟩

/-- Inverting a lambda typing: the domain is sortable, the body is typed
under the extended context, and the type is the corresponding Π-type. -/
theorem lamDep_inv {env : Env} {Γ : Ctx} {A t B : Tm}
    (h : HasTypeDep env Γ (.lam A t) B) :
    ∃ (B0 : Tm) (i : Nat), B = .pi A B0 ∧
      HasTypeDep env Γ A (.sort i) ∧ HasTypeDep env (A :: Γ) t B0 := by
  cases h with
  | lam Γ' A' t' B' i hA ht =>
      exact ⟨B', i, rfl, hA, ht⟩

/-- Substituting a shifted context type through `betaSub` undoes the shift:
the new variable is not free in a shifted type, and every older variable is
moved back down. -/
theorem subst_betaSub_shift (u B : Tm) :
    Tm.subst (betaSub u) (Tm.shift 1 0 B) = B := by
  rw [subst_shift]
  have hfun : (fun x => betaSub u (x + 1)) = Tm.var := by
    funext x
    rfl
  rw [hfun, subst_var]

/-- The dependent context morphism from the extended context `A :: Γ` back to
`Γ`: the newest variable is the argument, and the older variables move down by
one.  Its variable-0 clause is the argument's typing; on the tail it is the
variable rule, because substituting a shifted context type undoes the shift. -/
theorem betaCtxMapDep {env : Env} {Γ : Ctx} {A u : Tm}
    (hu : HasTypeDep env Γ u A) :
    CtxMapDep env (betaSub u) (A :: Γ) Γ := by
  intro x A' hx
  cases x with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hx
      subst hx
      have h0 : betaSub u 0 = u := rfl
      rw [h0, subst_betaSub_shift u A]
      exact hu
  | succ y =>
      simp only [ctxLookup] at hx
      cases hl : ctxLookup Γ y with
      | none => simp [hl] at hx
      | some A0 =>
          simp [hl] at hx
          subst hx
          have h1 : betaSub u (y + 1) = Tm.var y := rfl
          rw [h1, subst_betaSub_shift u A0]
          exact HasTypeDep.var (env := env) Γ y A0 hl

/-- Beta contraction preserves dependent typing: a well-typed application of
a lambda contracts to the substituted body at the same type. -/
theorem betaDep_preserves_hasType {env : Env} {Γ : Ctx} {A t u B : Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (h : HasTypeDep env Γ (.app (.lam A t) u) B) :
    HasTypeDep env Γ (Tm.subst0 u t) B := by
  obtain ⟨A', B', hf, hu, hB⟩ := appDep_inv h
  obtain ⟨B0, i, hpi, _hA, hbody⟩ := lamDep_inv hf
  injection hpi with hAeq hBeq
  subst hAeq
  subst hBeq
  have hσ := betaCtxMapDep (env := env) (Γ := Γ) (u := u) hu
  have hres := hasTypeDep_subst_general (env := env)
    hEnv hFull hArity hOrder hσ hbody
  simpa [subst_betaSub, hB] using hres

end Transport.Mltt.BetaDep
