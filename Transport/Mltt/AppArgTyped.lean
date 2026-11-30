import Transport.Mltt.HasTypeDepConv

/-!
# Type preservation for a typed application-argument step

Reducing an application's argument by a contextual dependent step moves the
application's result type from `subst0 u B` to `subst0 u' B`.  The two
substituted families are convertible because `StepDepConv.subst0` applies the
argument conversion inside the fixed family `B`.

The step alone does not supply a typing for the reduct, so the statement is
conditional on `u'` being typed at `A`; the typing of `app f u'` is then the
ordinary `HasTypeDep.app` rule, and the result type is transported along the
argument conversion.  No `case` scrutinee step or other contextual position is
covered here.
-/

namespace Transport.Mltt.Dependent

/-- A typed dependent application whose argument takes a contextual dependent
step is typed, up to conversion, at the original result type `subst0 u B`. -/
theorem appArg_hasTypeConv
    {env : Env} {Γ : Ctx} {f u u' A B : Tm}
    (hf : HasTypeDep env Γ f (.pi A B))
    (hu' : HasTypeDep env Γ u' A)
    (hstep : StepDepCtx env u u') :
    HasTypeDepConv env Γ (.app f u') (Tm.subst0 u B) :=
  .conv (.ofHasTypeDep (.app Γ f u' A B hf hu'))
    (.symm (StepDepConv.subst0 hstep.toConv))

end Transport.Mltt.Dependent
