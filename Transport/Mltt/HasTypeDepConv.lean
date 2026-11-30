import Transport.Mltt.StepDepConv

set_option linter.deprecated false

/-!
# Dependent typing up to conversion

`HasTypeDepConv env` closes `HasTypeDep env` under conversion of the type: an
embedded derivation may transport its result type along `StepDepConv`, the
equivalence closure of the contextual dependent step relation defined in
`Transport.Mltt.StepDepConv`.

The relation deliberately adds no application or congruence rule.  Its only
constructors are the embedding `ofHasTypeDep` and the conversion rule `conv`,
and neither changes the term, so the relation says nothing beyond "this term
is typed at a type convertible to the embedded one".  Because `conv` consumes
`StepDepConv` directly, `StepDepConv` already contains the head relation, and
the identity conversion needs no bridge lemma: `ofHasTypeDep` is the
embedding, while the reflexive case of `StepDepConv` leaves the embedding
unchanged.

The file proves beta stability: contracting a typed beta redex keeps the
typing up to conversion.  The `conv` constructors leave the term fixed, so
they are peeled off and reapplied around the `HasTypeDep` case, where ordinary
subject reduction `stepDep_beta_hasType` types the reduct at the application's
own type.  No iota or `J` soundness is claimed, and no general contextual type
preservation or new conversion congruence is introduced.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt.Scoped

/-- `HasTypeDep` up to conversion of the type.  `ofHasTypeDep` embeds a
dependent typing derivation; `conv` transports its type along `StepDepConv`,
leaving the term fixed. -/
inductive HasTypeDepConv (env : Env) : Ctx → Tm → Tm → Prop
  | ofHasTypeDep {Γ : Ctx} {t A : Tm} :
      HasTypeDep env Γ t A → HasTypeDepConv env Γ t A
  | conv {Γ : Ctx} {t A B : Tm} :
      HasTypeDepConv env Γ t A → StepDepConv env A B →
      HasTypeDepConv env Γ t B

/-- Beta contraction preserves dependent typing up to conversion.  Only the
`ofHasTypeDep` case changes the term, and it is handled by the dependent beta
subject reduction of `stepDep_beta_hasType`; each `conv` constructor leaves
the term unchanged and is peeled off, with the recursive result re-converted
along the same step at the end. -/
theorem betaDepConv_preserves_hasType
    {env : Env} {Γ : Ctx} {A t u B : Tm}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (h : HasTypeDepConv env Γ (.app (.lam A t) u) B) :
    HasTypeDepConv env Γ (Tm.subst0 u t) B := by
  -- The term is unchanged by `conv`, so the induction keeps it fixed and
  -- carries the equation identifying it with the beta redex.
  have aux : ∀ (s : Tm) (B' : Tm), HasTypeDepConv env Γ s B' →
      s = .app (.lam A t) u →
      HasTypeDepConv env Γ (Tm.subst0 u t) B' := by
    intro s B' hs
    induction hs with
    | ofHasTypeDep hdep =>
        intro hEq
        subst hEq
        exact .ofHasTypeDep
          (stepDep_beta_hasType hEnv hFull hArity hOrder hdep)
    | conv hconv hstep ih =>
        intro hEq
        exact .conv (ih hEq) hstep
  exact aux (.app (.lam A t) u) B h rfl

end Transport.Mltt.Dependent
