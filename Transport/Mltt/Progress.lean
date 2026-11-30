import Transport.Mltt.StepDepConv

/-!
# Progress on the lambda-calculus fragment

`StepDepCtx` closes the dependent head relation under the function and
argument positions of an application and under the scrutinee of a `case`.  A
closed, well-typed term built from variables, sorts, `Π`, `λ` and application
is then either a value — a sort, a `Π`-type, or a `λ` — or takes a
`StepDepCtx` step.

The function position is what the fragment needs.  The empty context has no
variable, and `sort` and `pi` are typed at a sort, so the only values typed at
a `Π`-type are `λ`-abstractions (`value_pi_lam`).  An application whose
function is a value therefore beta-reduces, and one whose function steps moves
by `StepDepCtx.appFun`; `StepDepCtx.appArg` covers the argument step and is not
needed for progress.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-- Values of the fragment: sorts, `Π`-types, and `λ`-abstractions. -/
inductive Value : Tm → Prop
  | sort (i : Nat) : Value (.sort i)
  | pi (A B : Tm) : Value (.pi A B)
  | lam (A t : Tm) : Value (.lam A t)

/-- The lambda-calculus syntax fragment: variables, sorts, `Π`, `λ`, and
application, closed under subterms.  It contains no `ind`, `roll`, `case` or
`fix`, mirroring `Transport.Mltt.Subst.Simple`. -/
inductive FunFrag : Tm → Prop
  | var (x : Nat) : FunFrag (.var x)
  | sort (i : Nat) : FunFrag (.sort i)
  | pi {A B : Tm} : FunFrag A → FunFrag B → FunFrag (.pi A B)
  | lam {A t : Tm} : FunFrag A → FunFrag t → FunFrag (.lam A t)
  | app {t u : Tm} : FunFrag t → FunFrag u → FunFrag (.app t u)

/-- A value at a `Π`-type is a `λ`-abstraction.  `sort` and `pi` are typed at a
sort, not at a `Π`, and `Value` has no variable constructor. -/
theorem value_pi_lam {env : Env} {Γ : Ctx} {f A B : Tm}
    (hv : Value f) (hf : HasType env Γ f (.pi A B)) :
    ∃ X t, f = .lam X t := by
  cases hv with
  | sort i => cases hf
  | pi X Y => cases hf
  | lam X t => exact ⟨X, t, rfl⟩

/-- Progress on the fragment: a closed, well-typed fragment term is a value or
takes a contextual dependent step. -/
theorem progress_function {env : Env} {t A : Tm}
    (h : HasType env [] t A) (hf : FunFrag t) :
    Value t ∨ ∃ t', StepDepCtx env t t' := by
  revert h
  induction hf generalizing A with
  | var x =>
      intro h
      cases h with
      | var _ _ _ hx => simp [ctxLookup] at hx
  | sort i =>
      intro h
      exact Or.inl (Value.sort i)
  | pi hA hB ihA ihB =>
      intro h
      exact Or.inl (Value.pi _ _)
  | lam hA ht ihA iht =>
      intro h
      exact Or.inl (Value.lam _ _)
  | app hfF hfU ihF ihU =>
      intro h
      cases h with
      | app _ _ _ A0 B0 hfTy huTy =>
          rcases ihF (A := .pi A0 B0) hfTy with hv | ⟨g, hstep⟩
          · obtain ⟨X, body, hflam⟩ := value_pi_lam hv hfTy
            rw [hflam]
            exact Or.inr ⟨_, StepDepCtx.ofStep (StepDep.beta X body _)⟩
          · exact Or.inr ⟨_, StepDepCtx.appFun hstep⟩

end Transport.Mltt.Dependent
