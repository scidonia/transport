import Transport.Mltt.StepDepConv

set_option linter.deprecated false

/-!
# Dependent typing up to conversion

`HasTypeDepConv env` closes `HasTypeDep env` under conversion of the type: an
embedded derivation may transport its result type along `StepDepConv`, the
equivalence closure of the contextual dependent step relation defined in
`Transport.Mltt.StepDepConv`.

The relation adds three constructors to the dependent judgment: the embedding
`ofHasTypeDep`, the conversion rule `conv`, and a dependent `case` rule.
`ofHasTypeDep` and `conv` do not change the term, so on their own they say
nothing beyond "this term is typed at a type convertible to the embedded
one".  Because `conv` consumes `StepDepConv` directly, `StepDepConv` already
contains the head relation, and the identity conversion needs no bridge
lemma: `ofHasTypeDep` is the embedding, while the reflexive case of
`StepDepConv` leaves the embedding unchanged.

The `case` rule re-types a dependent elimination at a scrutinee whose typing
is only conversion-aware, keeping the source rule's lookup, motive, branch,
and arity premises.  It concludes at the motive instantiated at the case's own
scrutinee and index arguments, so a source instance at a different scrutinee
is related to it by the substitution lemmas rather than by the rule.
`substMany_cons_shift` is the decomposition that makes that possible:
substituting a cons argument list is substituting the head at variable `0`
and the tail lifted under a binder.

The file proves beta stability: contracting a typed beta redex keeps the
typing up to conversion.  The `conv` constructors leave the term fixed, so
they are peeled off and reapplied around the `HasTypeDep` case, where ordinary
subject reduction `stepDep_beta_hasType` types the reduct at the application's
own type.  No iota or `J` soundness is claimed, and no general contextual type
preservation or new conversion congruence is introduced.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken

/-- `HasTypeDep` up to conversion of the type.  `ofHasTypeDep` embeds a
dependent typing derivation; `conv` transports its type along `StepDepConv`,
leaving the term fixed; `case` re-types a dependent elimination at a
conversion-aware scrutinee. -/
inductive HasTypeDepConv (env : Env) : Ctx → Tm → Tm → Prop
  | ofHasTypeDep {Γ : Ctx} {t A : Tm} :
      HasTypeDep env Γ t A → HasTypeDepConv env Γ t A
  | conv {Γ : Ctx} {t A B : Tm} :
      HasTypeDepConv env Γ t A → StepDepConv env A B →
      HasTypeDepConv env Γ t B
  | case (Γ : Ctx) (I n : Nat) (sig : IndSig) (scrut C : Tm)
      (brs : List Tm) (i : Nat) (args : List Tm) :
      lookupIndStrict env I = some sig ->
      n = sig.indices.length ->
      args.length = sig.params.length + sig.indices.length ->
      HasTypeDepConv env Γ scrut (.ind I args) ->
      HasTypeDepConv env (caseMotiveCtx Γ I sig (args.take sig.params.length))
        C (.sort i) ->
      brs.length = sig.ctors.length ->
      (∀ (c : Nat) (ctor : CtorSig) (br : Tm),
        lookupCtor sig c = some ctor ->
        Tm.branch brs c = some br ->
        HasTypeDepConv env Γ br
          (branchPi I c ctor (args.take sig.params.length) C)) ->
      HasTypeDepConv env Γ (.case I n scrut C brs)
        (substMany ([scrut] ++ (args.drop sig.params.length).reverse) C)

/-- Substituting a cons argument list splits the head at variable `0` and the
tail lifted under a binder.  The tail's substitution is `upSub` of its
telescopic substitution: the head takes variable `0`, and `upSub` keeps the
tail's own lowering at indices beyond the list, which a plain shift of the
tail does not. -/
theorem substMany_cons_shift (s : Tm) (rest : List Tm) (C : Tm) :
    substMany (s :: rest) C
      = Tm.subst0 s (Tm.subst (Tm.upSub (substFun rest)) C) := by
  rw [substMany_eq_subst, subst0_eq_substMany, substMany_eq_subst,
    Transport.Mltt.Subst.subst_subst]
  congr 1
  exact (Transport.Mltt.BranchApply.substFun_cons_upSub s rest).symm

/-- Substituting a convertible term as the head of an argument list gives
convertible instances: both sides are the head substituted into the same
family `Tm.subst (Tm.upSub (substFun rest)) C`. -/
theorem substMany_cons_conv {env : Env} {s s' : Tm} {rest : List Tm}
    {C : Tm} (h : StepDepConv env s s') :
    StepDepConv env (substMany (s' :: rest) C)
      (substMany (s :: rest) C) := by
  rw [substMany_cons_shift s' rest C, substMany_cons_shift s rest C]
  exact StepDepConv.symm
    (StepDepConv.subst0 (B := Tm.subst (Tm.upSub (substFun rest)) C) h)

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
        -- The `case` rule's recursive premises read a different context, so
        -- the induction generalizes the context and carries the source
        -- derivation `h` into the motive.  Passing it back leaves the
        -- recursive result unchanged.
        exact .conv (ih h hEq) hstep
    | case =>
        -- A `case` term is not a beta redex, so the term equation is absurd.
        intro hEq
        cases hEq
  exact aux (.app (.lam A t) u) B h rfl

end Transport.Mltt.Dependent
