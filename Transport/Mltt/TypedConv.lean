import Transport.Mltt.StepDepConv

/-!
# Typed conversion of dependent types

`TypedConv env Γ i A B` is the untyped conversion `StepDepConv env A B`
restricted to types of one sort: `A` and `B` are both typed at `.sort i`.
It is therefore a refinement of `StepDepConv`, not a rival relation.

The file records the typing inversion facts the judgment needs
(`hasType_var_inv`, `hasType_sort_inv`, `hasType_pi_inv`), then defines
`TypedConv` and proves its equivalence laws, the scoped `Π` closure and the
sort-index law.  Two conversion-shape facts close the file: untyped conversion
is not rigid, so head-rigidity cannot be stated (`stepDepConv_not_rigid`), and
the judgment has a non-reflexive instance between a `Π` and a β-redex of the
same sort (`typedConv_nonvacuous`).
-/

namespace Transport.Mltt.Dependent

/-- Variable typing inversion: the variable rule fixes its type to the lookup. -/
theorem hasType_var_inv {env : Env} {Γ : Ctx} {x : Nat} {A : Tm} (h : HasType env Γ (.var x) A) : ctxLookup Γ x = some A := by
  cases h with
  | var Γ' x' A' hlookup => exact hlookup

/-- Sort typing inversion: a sort is typed only at the next sort. -/
theorem hasType_sort_inv {env : Env} {Γ : Ctx} {i : Nat} {A : Tm} (h : HasType env Γ (.sort i) A) : A = .sort (i + 1) := by
  cases h with
  | sort Γ' i' => rfl

/-- Π typing inversion: a Π is typed at the maximum of its domain and codomain
sort levels, with the codomain typed in the extended context. -/
theorem hasType_pi_inv {env : Env} {Γ : Ctx} {A B T : Tm} (h : HasType env Γ (.pi A B) T) : ∃ i j : Nat, T = .sort (Nat.max i j) ∧ HasType env Γ A (.sort i) ∧ HasType env (ctxExtend Γ A) B (.sort j) := by
  cases h with
  | pi Γ' A' B' i j hA hB => exact ⟨i, j, rfl, hA, hB⟩

/-- Typed conversion: two types of the same sort related by the untyped
conversion. -/
def TypedConv (env : Env) (Γ : Ctx) (i : Nat) (A B : Tm) : Prop := HasType env Γ A (.sort i) ∧ HasType env Γ B (.sort i) ∧ StepDepConv env A B

/-- The forgetful projection: a typed conversion is an untyped conversion. -/
theorem TypedConv.toConv {env : Env} {Γ : Ctx} {i : Nat} {A B : Tm} (h : TypedConv env Γ i A B) : StepDepConv env A B := h.2.2

/-- Reflexivity of typed conversion. -/
theorem TypedConv.refl {env : Env} {Γ : Ctx} {i : Nat} {A : Tm} (hA : HasType env Γ A (.sort i)) : TypedConv env Γ i A A := ⟨hA, hA, StepDepConv.refl A⟩

/-- Symmetry of typed conversion. -/
theorem TypedConv.symm {env : Env} {Γ : Ctx} {i : Nat} {A B : Tm} (h : TypedConv env Γ i A B) : TypedConv env Γ i B A := ⟨h.2.1, h.1, StepDepConv.symm h.2.2⟩

/-- Transitivity of typed conversion. -/
theorem TypedConv.trans {env : Env} {Γ : Ctx} {i : Nat} {A B C : Tm} (h₁ : TypedConv env Γ i A B) (h₂ : TypedConv env Γ i B C) : TypedConv env Γ i A C := ⟨h₁.1, h₂.2.1, StepDepConv.trans h₁.2.2 h₂.2.2⟩

/-- Π formation closure, scoped: both extended-context typings and the
codomain conversion are hypotheses. -/
theorem TypedConv.pi {env : Env} {Γ : Ctx} {i j : Nat} {A A' B B' : Tm} (hA : TypedConv env Γ i A A') (hB : HasType env (ctxExtend Γ A) B (.sort j)) (hB' : HasType env (ctxExtend Γ A') B' (.sort j)) (hconv : StepDepConv env B B') : TypedConv env Γ (Nat.max i j) (.pi A B) (.pi A' B') :=
  ⟨HasType.pi Γ A B i j hA.1 hB, HasType.pi Γ A' B' i j hA.2.1 hB',
    StepDepConv.pi hA.2.2 hconv⟩

/-- The sort index of a converted sort is fixed. -/
theorem TypedConv.sortIdx {env : Env} {Γ : Ctx} {i k : Nat} {B : Tm} (h : TypedConv env Γ i (.sort k) B) : i = k + 1 := by
  simpa using hasType_sort_inv h.1

/-- Untyped conversion is not rigid: a sort converts to a β-redex. -/
theorem stepDepConv_not_rigid {env : Env} : StepDepConv env (.sort 0) (.app (.lam (.sort 1) (.sort 0)) (.sort 1)) := by
  simpa [Tm.subst0, Tm.subst] using
    StepDepConv.symm (StepDepConv.ofStep (StepDep.beta (.sort 1) (.sort 0) (.sort 1)))

/-- Non-reflexive typed conversion between a Π and its β-redex at one sort. -/
theorem typedConv_nonvacuous {env : Env} : TypedConv env [.sort 0] 1 (.pi (.sort 0) (.sort 0)) (.app (.lam (.sort 0) (.pi (.sort 0) (.sort 0))) (.var 0)) := by
  have hpi : HasType env [.sort 0] (.pi (.sort 0) (.sort 0)) (.sort 1) :=
    HasType.pi [.sort 0] (.sort 0) (.sort 0) 1 1
      (HasType.sort _ 0) (HasType.sort _ 0)
  refine ⟨hpi, ?_, ?_⟩
  · simpa [Tm.subst0, Tm.subst] using
      (HasType.app [.sort 0]
        (.lam (.sort 0) (.pi (.sort 0) (.sort 0))) (.var 0) (.sort 0) (.sort 1)
        (HasType.lam [.sort 0] (.sort 0) (.pi (.sort 0) (.sort 0)) (.sort 1) 1
          (HasType.sort _ 0)
          (HasType.pi _ (.sort 0) (.sort 0) 1 1 (HasType.sort _ 0) (HasType.sort _ 0)))
        (HasType.var _ 0 (.sort 0) (by simp [ctxLookup, Tm.shift, Tm.rename])))
  · simpa [Tm.subst0, Tm.subst] using
      StepDepConv.symm
        (StepDepConv.ofStep (StepDep.beta (.sort 0) (.pi (.sort 0) (.sort 0)) (.var 0)))

end Transport.Mltt.Dependent
