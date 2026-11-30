import Transport.Mltt.HasTypeDepConv

/-!
# The well-typed fragment of the dependent contextual step

`StepDepCtx env` is untyped: its `appFun`, `appArg` and `caseScrut`
constructors lift a contextual step into a term's subpositions without asking
that the endpoints be typed.  `StepDepTyped env Γ A t t'` filters that
relation to the steps whose two endpoints are both typed at `A`, up to
conversion.  It is a filter on
`StepDepCtx`, not a new reduction rule: nothing is added to the untyped
relation, and `StepDepCtx` itself gains no typing fields.

Recording both endpoint typings is what lets a theorem assume a typed step
without claiming that the untyped closure is type-preserving.  The fragment is
strictly smaller than the untyped relation: it excludes a step over an
ill-typed application argument and an index-changing `caseScrut` trace, whose
reducts the typing judgment does not reach.  `erase` recovers the untyped step
from a typed one; the converse is not available, and not every untyped step is
typable.
-/

namespace Transport.Mltt.Dependent

/-- The well-typed fragment of the contextual dependent step relation: a
contextual step whose source and target are both typed at `A` up to
conversion. -/
def StepDepTyped (env : Env) (Γ : Ctx) (A : Tm) (t t' : Tm) : Prop :=
  StepDepCtx env t t' ∧
  HasTypeDepConv env Γ t A ∧
  HasTypeDepConv env Γ t' A

namespace StepDepTyped

/-- A typed step is a contextual step. -/
theorem erase {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : StepDepCtx env t t' :=
  h.1

/-- A typed step's source is typed at `A`. -/
theorem src {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : HasTypeDepConv env Γ t A :=
  h.2.1

/-- A typed step's target is typed at `A`. -/
theorem tgt {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : HasTypeDepConv env Γ t' A :=
  h.2.2

/-- A typed step is a conversion. -/
theorem toConv {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : StepDepConv env t t' :=
  h.erase.toConv

/-- Subject reduction at the target of a typed step: the reduct is typed at the
source term's type.  This is the target endpoint's typing carried by the
filter, not a new derivation. -/
theorem subject_reduction {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : HasTypeDepConv env Γ t' A :=
  h.tgt

/-- Build a typed step from a contextual step and the two endpoint typings. -/
theorem ofStep {env : Env} {Γ : Ctx} {A t t' : Tm}
    (hstep : StepDepCtx env t t')
    (hsrc : HasTypeDepConv env Γ t A)
    (htgt : HasTypeDepConv env Γ t' A) :
    StepDepTyped env Γ A t t' :=
  ⟨hstep, hsrc, htgt⟩

end StepDepTyped

end Transport.Mltt.Dependent
