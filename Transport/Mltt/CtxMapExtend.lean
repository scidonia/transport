import Transport.Mltt.HasTypeRenameGeneral
import Transport.Mltt.ScopedSubst
import Transport.Mltt.Subst

/-!
# Extending a typed context morphism under a binder

`CtxMap env σ Γ Δ` says that `σ` carries every variable of `Γ` to a term of the
same substituted type in `Δ`; `CtxMap.id` is its identity instance.  This file
proves the step a substitution theorem needs at a binder: the morphism survives
one, mapping the new variable `0` to itself and shifting the old variables past
it.

The head case is the variable rule, whose type is the substituted binder once
`Tm.subst (Tm.upSub σ) (Tm.shift 1 0 A)` is rewritten by `subst_upSub_shift`.
The tail case first obtains the tail's typing in `Δ` from the morphism, then
weakening it under the fresh binder.  Weakening at the renamer `Tm.shiftSub 1 0`
is `hasType_rename_general` with `Wk_insert_front`, which is why the environment
must carry the telescope invariant `WellFormedEnv`, the uniform constructor
result-index arity `EnvIndexArity`, and the branch-ordering invariant
`EnvBranchOrdered`.
-/

namespace Transport.Mltt

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Subst

/-- A typed context morphism extends under a binder: the fresh variable is
mapped to itself at the substituted binder type, and the previous variables are
shifted past the new binder. -/
theorem CtxMap.extend {env : Env} {σ : Nat → Tm} {Γ Δ : Ctx} {A : Tm}
    (hEnv : WellFormedEnv env) (hArity : EnvIndexArity env)
    (hOrder : EnvBranchOrdered env)
    (h : CtxMap env σ Γ Δ) :
    CtxMap env (Tm.upSub σ) (A :: Γ) (Tm.subst σ A :: Δ) := by
  intro x A' hx
  cases x with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hx
      subst hx
      have h0 : Tm.upSub σ 0 = Tm.var 0 := rfl
      rw [h0, subst_upSub_shift]
      exact HasType.var _ 0 _ rfl
  | succ y =>
      simp only [ctxLookup] at hx
      cases hl : ctxLookup Γ y with
      | none => simp [hl] at hx
      | some A0 =>
          simp [hl] at hx
          subst hx
          have hbase : HasType env Δ (σ y) (Tm.subst σ A0) := h y A0 hl
          have hshift := hasType_rename_general (env := env) hEnv hArity hOrder
            (Wk_insert_front (Tm.subst σ A) Δ) hbase
          have hshift' : HasType env (Tm.subst σ A :: Δ)
              (Tm.shift 1 0 (σ y)) (Tm.shift 1 0 (Tm.subst σ A0)) := by
            simpa [Tm.shift] using hshift
          simpa [Tm.upSub, subst_upSub_shift] using hshift'

end Transport.Mltt
