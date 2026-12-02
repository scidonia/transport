import Transport.Mltt.StepDepConv
import Transport.Mltt.TypedConv

set_option linter.deprecated false

/-!
# Dependent typing up to conversion

`HasTypeDepConv env` closes `HasType env` under conversion of the type: an
embedded derivation may transport its result type along `StepDepConv`, the
equivalence closure of the contextual dependent step relation defined in
`Transport.Mltt.StepDepConv`.

The relation adds three constructors to the typing judgment: the embedding
`ofHasType`, the conversion rule `conv`, and a dependent `case` rule.
`ofHasType` and `conv` do not change the term, so on their own they say
nothing beyond "this term is typed at a type convertible to the embedded
one".  Because `conv` consumes `StepDepConv` directly, `StepDepConv` already
contains the head relation, and the identity conversion needs no bridge
lemma: `ofHasType` is the embedding, while the reflexive case of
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
they are peeled off and reapplied around the `HasType` case, where ordinary
subject reduction `stepDep_beta_hasType` types the reduct at the application's
own type.  No iota or `J` soundness is claimed, and no general contextual type
preservation or new conversion congruence is introduced.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken

/-- `HasType` up to conversion of the type.  `ofHasType` embeds a
typing derivation; `conv` transports its type along `StepDepConv`,
leaving the term fixed; `case` re-types a dependent elimination at a
conversion-aware scrutinee. -/
inductive HasTypeDepConv (env : Env) : Ctx → Tm → Tm → Prop
  | ofHasType {Γ : Ctx} {t A : Tm} :
      HasType env Γ t A → HasTypeDepConv env Γ t A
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
`ofHasType` case changes the term, and it is handled by the dependent beta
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
    | ofHasType hdep =>
        intro hEq
        subst hEq
        exact .ofHasType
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

/-! ## Typed conversion and the application obstruction -/

/-- Elimination principle for conversion-aware typing: either the term has a
`HasType` derivation whose type converts to the stated one, or it is a `case`
term. -/
theorem hasTypeDepConv_elim {env : Env} {Γ : Ctx} {t A : Tm} (h : HasTypeDepConv env Γ t A) : (∃ A' : Tm, HasType env Γ t A' ∧ StepDepConv env A' A) ∨ (∃ (I n : Nat) (s C : Tm) (brs : List Tm), t = .case I n s C brs) := by
  induction h with
  | ofHasType hdep => exact Or.inl ⟨_, hdep, StepDepConv.refl _⟩
  | conv hconv hstep ih =>
      rcases ih with ⟨A', ht, hcv⟩ | ⟨I, n, s, C, brs, ht⟩
      · exact Or.inl ⟨A', ht, StepDepConv.trans hcv hstep⟩
      · exact Or.inr ⟨I, n, s, C, brs, ht⟩
  | case Γ' I n sig scrut C brs i args _ _ _ _ _ _ _ =>
      exact Or.inr ⟨I, n, scrut, C, brs, rfl⟩

/-- A typed conversion transports a typing. -/
theorem typedConv_transport {env : Env} {Γ : Ctx} {i : Nat} {A B t : Tm} (h : TypedConv env Γ i A B) (ht : HasType env Γ t A) : HasTypeDepConv env Γ t B :=
  .conv (.ofHasType ht) h.2.2

/-- The obstruction's closed β-redex. -/
def obstructB : Tm := .app (.lam (.sort 1) (.sort 0)) (.sort 1)

/-- The obstruction's one-entry context. -/
def obstructCtx : Ctx := [obstructB]

/-- The obstruction's function. -/
def obstructF : Tm := .lam (.sort 0) (.pi (.var 0) (.sort 0))

/-- The obstruction's β-reduct. -/
def obstructPi : Tm := .pi (.var 0) (.sort 0)

/-- The untyped conversion the obstruction uses. -/
theorem obstructB_conv {env : Env} : StepDepConv env obstructB (.sort 0) := by
  simpa [obstructB, Tm.subst0, Tm.subst] using
    StepDepConv.ofStep (StepDep.beta (.sort 1) (.sort 0) (.sort 1))

/-- The app rule's argument premise is inhabited at the obstruction. -/
theorem obstruct_var_conv {env : Env} : HasTypeDepConv env obstructCtx (.var 0) (.sort 0) :=
  .conv (.ofHasType (HasType.var obstructCtx 0 obstructB
    (by simp [obstructCtx, obstructB, ctxLookup, Tm.shift, Tm.rename])))
    (obstructB_conv (env := env))

/-- The app rule's function premise is inhabited at the obstruction. -/
theorem obstructF_typed {env : Env} : HasTypeDepConv env obstructCtx obstructF (.pi (.sort 0) (.sort 1)) :=
  .ofHasType
    (HasType.lam obstructCtx (.sort 0) (.pi (.var 0) (.sort 0)) (.sort 1) 1
      (HasType.sort _ 0)
      (HasType.pi (ctxExtend obstructCtx (.sort 0)) (.var 0) (.sort 0) 0 1
        (HasType.var (ctxExtend obstructCtx (.sort 0)) 0 (.sort 0)
          (by simp [ctxExtend, ctxLookup, Tm.shift, Tm.rename]))
        (HasType.sort _ 0)))

/-- The obstruction's redex is not a type. -/
theorem obstructB_untyped {env : Env} {T : Tm} : ¬ HasType env obstructCtx obstructB T := by
  intro h
  obtain ⟨A, B0, hf, hu, _⟩ := Transport.Mltt.BetaDep.appDep_inv h
  obtain ⟨B0', i, hty, _, _⟩ := Transport.Mltt.BetaDep.lamDep_inv hf
  have hA2 : A = .sort 2 := hasType_sort_inv hu
  have hA1 : A = .sort 1 := by
    injection hty
  rw [hA2] at hA1
  cases hA1

/-- The obstruction's untyped conversion is not a typed conversion. -/
theorem obstructB_not_typedConv {env : Env} {i : Nat} : ¬ TypedConv env obstructCtx i obstructB (.sort 0) :=
  fun h => obstructB_untyped h.1

/-- The obstruction's β-reduct has no conversion-aware typing. -/
theorem obstructPi_untyped {env : Env} {T : Tm} : ¬ HasTypeDepConv env obstructCtx obstructPi T := by
  intro h
  rcases hasTypeDepConv_elim h with ⟨A', hA', _⟩ | ⟨I, n, s, C, brs, heq⟩
  · obtain ⟨i, j, _, hdom, _⟩ := hasType_pi_inv hA'
    have hlook : ctxLookup obstructCtx 0 = some (.sort i) := hasType_var_inv hdom
    have hB : ctxLookup obstructCtx 0 = some obstructB := by
      simp [obstructCtx, obstructB, ctxLookup, Tm.shift, Tm.rename]
    rw [hB] at hlook
    have hEq : obstructB = .sort i := Option.some.inj hlook
    change Tm.app (.lam (.sort 1) (.sort 0)) (.sort 1) = Tm.sort i at hEq
    cases hEq
  · change Tm.pi (.var 0) (.sort 0) = Tm.case I n s C brs at heq
    cases heq

/-- The obstructed application has no conversion-aware typing. -/
theorem obstructApp_untyped {env : Env} {T : Tm} : ¬ HasTypeDepConv env obstructCtx (.app obstructF (.var 0)) T := by
  intro h
  rcases hasTypeDepConv_elim h with ⟨A', hA', _⟩ | ⟨I, n, s, C, brs, heq⟩
  · obtain ⟨A, B0, hf, hu, _⟩ := Transport.Mltt.BetaDep.appDep_inv hA'
    obtain ⟨B0', i, hty, _, _⟩ := Transport.Mltt.BetaDep.lamDep_inv hf
    have hA0 : A = .sort 0 := by
      injection hty
    have hlook : ctxLookup obstructCtx 0 = some A := hasType_var_inv hu
    have hB : ctxLookup obstructCtx 0 = some obstructB := by
      simp [obstructCtx, obstructB, ctxLookup, Tm.shift, Tm.rename]
    rw [hB] at hlook
    have hEq : obstructB = A := Option.some.inj hlook
    rw [hA0] at hEq
    change Tm.app (.lam (.sort 1) (.sort 0)) (.sort 1) = Tm.sort 0 at hEq
    cases hEq
  · change Tm.app (.lam (.sort 0) (.pi (.var 0) (.sort 0))) (.var 0)
      = Tm.case I n s C brs at heq
    cases heq

/-- No conversion-aware application rule of the stated form is admissible. -/
theorem convApp_rule_not_derivable : ¬ (∀ {env : Env} {Γ : Ctx} {f u A B : Tm}, HasTypeDepConv env Γ f (.pi A B) → HasTypeDepConv env Γ u A → HasTypeDepConv env Γ (.app f u) (Tm.subst0 u B)) := by
  intro rapp
  exact obstructApp_untyped (env := ([] : Env))
    (rapp (env := ([] : Env)) obstructF_typed obstruct_var_conv)

/-- The conversion-aware application rule contradicts β-preservation. -/
theorem convApp_rule_incompatible_with_beta (hpres : ∀ {env : Env} {Γ : Ctx} {t t' A : Tm}, HasTypeDepConv env Γ t A → StepDep env t t' → HasTypeDepConv env Γ t' A) (rapp : ∀ {env : Env} {Γ : Ctx} {f u A B : Tm}, HasTypeDepConv env Γ f (.pi A B) → HasTypeDepConv env Γ u A → HasTypeDepConv env Γ (.app f u) (Tm.subst0 u B)) : False := by
  have hredex : HasTypeDepConv ([] : Env) obstructCtx (.app obstructF (.var 0))
      (Tm.subst0 (.var 0) (.sort 1)) :=
    rapp obstructF_typed obstruct_var_conv
  have hpi : HasTypeDepConv ([] : Env) obstructCtx obstructPi
      (Tm.subst0 (.var 0) (.sort 1)) := by
    simpa [obstructPi, Tm.subst0, Tm.subst] using
      hpres hredex (StepDep.beta (.sort 0) (.pi (.var 0) (.sort 0)) (.var 0))
  exact obstructPi_untyped hpi

end Transport.Mltt.Dependent
