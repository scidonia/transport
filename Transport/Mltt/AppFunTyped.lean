import Transport.Mltt.Core

/-!
# The dependent function-step typing

`HasType.app` types `.app f u` at `Tm.subst0 u B` when `f` is typed at the
`Π`-type `.pi A B` and `u` at its domain `A`.  The lemma below gives that rule
a standalone name, so a caller can cite the function-step typing without
referring to the judgment's constructor.

The premises are `HasType`, not `HasTypeDepConv`.  A conversion-aware
version — premises `HasTypeDepConv env Γ f' (.pi A B)` and
`HasTypeDepConv env Γ u A`, conclusion
`HasTypeDepConv env Γ (.app f' u) (Tm.subst0 u B)` — is not available at this
boundary, and adding it as a constructor makes beta preservation false.
`HasTypeDepConv` tracks the type only up to the untyped conversion
`StepDepConv`, while beta contraction of a typed application needs the
argument typed at the binder's own domain and the `Π`-codomain to agree with
the declared one; neither follows from conversion-aware premises.

Concretely, in the context `[cxB]` with `cxB = (λ sort 1. sort 0) sort 1`:
`var 0` has type `sort 0` only up to conversion (its genuine type is the
context entry `cxB`, an application), the lambda
`λ sort 0. Π (var 0). sort 0` is typed at `Π (sort 0). sort 1`, so the
conversion-aware rule would type
`app (λ sort 0. Π (var 0). sort 0) (var 0)` at `sort 1`, while its beta
reduct is the `Π`-term `Π (var 0). sort 0`, which the variable rule cannot
type in that context because the lookup returns `cxB`, not a sort.  The beta
reduct therefore has no typing at the required type, and
`betaDepConv_preserves_hasType` would be false with that constructor present.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-- A dependent application: a function typed at a `Π`-type applied to an
argument typed at its domain is typed at the substituted codomain. -/
theorem appFun_hasType {env : Env} {Γ : Ctx} {f' u A B : Tm}
    (hf' : HasType env Γ f' (.pi A B))
    (hu : HasType env Γ u A) :
    HasType env Γ (.app f' u) (Tm.subst0 u B) :=
  HasType.app Γ f' u A B hf' hu

end Transport.Mltt.Dependent
