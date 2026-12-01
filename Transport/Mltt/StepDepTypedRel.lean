import Transport.Mltt.StepDepConv

set_option linter.deprecated false

/-!
# The derivational typed dependent step

`StepDepTyped env Γ A t t'` is the derivational view of a contextual
dependent step at the type index `A`.  Its five constructors `beta`, `iota`,
`appFun`, `appArg` and `caseScrut` conclude the step they derive at the type
index the step carries.

A constructor records the typed-context premises it needs to keep the step
well typed: the roll and motive typings of `iota`, the scrutinee and branch
typings of `caseScrut`, both function typings of `appFun`, and the function
and target-argument typings of `appArg`.  None of them stores the typing of
the whole step's target, so the relation is a derivational view of the typed
fragment rather than a filter, and the target typing has to follow from the
source typing together with the constructor's premises.

`erase` recovers the underlying untyped contextual step and `toConv` the
conversion between the endpoints.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Subst
open Transport.Mltt.BranchApply

inductive StepDepTyped (env : Env) : Ctx → Tm → Tm → Tm → Prop
  | beta {Γ A t u B} :
      StepDepTyped env Γ (Tm.subst0 u B) (.app (.lam A t) u) (Tm.subst0 u t)
  | iota {Γ : Ctx} {I n c : Nat} {sig : IndSig} {ctor : CtorSig} {args : List Tm}
      {C : Tm} {brs : List Tm} {br : Tm} {i : Nat} :
      lookupIndStrict env I = some sig →
      lookupCtor sig c = some ctor →
      args.length =
        sig.params.length + ctor.paramTys.length + ctor.recArgs.length →
      Tm.branch brs c = some br →
      n = sig.indices.length →
      ctor.indices.length = sig.indices.length →
      HasType env Γ (.roll I c args)
        (.ind I (args.take sig.params.length ++ ctor.indices.map (substMany args))) →
      HasType env (caseMotiveCtx Γ I sig (args.take sig.params.length))
        C (.sort i) →
      brs.length = sig.ctors.length →
      (∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
        lookupCtor sig c' = some ctor' →
        Tm.branch brs c' = some br' →
        HasType env Γ br'
          (branchPi I c' ctor' (args.take sig.params.length) C)) →
      (∀ d ∈ ctor.indices,
        WellScoped (sig.params.length + ctor.paramTys.length +
          ctor.recArgs.length) d) →
      (∀ (k : Nat) (a A : Tm),
        (args.drop sig.params.length)[k]? = some a →
        (branchTys I ctor (args.take sig.params.length))[k]? = some A →
        HasType env Γ a
          (substMany ((args.drop sig.params.length).take k).reverse A)) →
      StepDepTyped env Γ
        (substMany ([.roll I c args] ++
          (ctor.indices.map (substMany args)).reverse) C)
        (.case I n (.roll I c args) C brs)
        (applyMany br (args.drop sig.params.length))
  | appFun {Γ : Ctx} {f f' u A B : Tm} :
      HasType env Γ f (.pi A B) →
      HasType env Γ f' (.pi A B) →
      HasType env Γ u A →
      StepDepTyped env Γ (.pi A B) f f' →
      StepDepTyped env Γ (Tm.subst0 u B) (.app f u) (.app f' u)
  | appArg {Γ : Ctx} {f u u' A B : Tm} :
      HasType env Γ f (.pi A B) →
      HasType env Γ u' A →
      StepDepTyped env Γ A u u' →
      StepDepTyped env Γ (Tm.subst0 u B) (.app f u) (.app f u')
  | caseScrut {Γ : Ctx} {I n : Nat} {sig : IndSig} {s s' C : Tm}
      {brs : List Tm} {i : Nat} {args : List Tm} :
      lookupIndStrict env I = some sig →
      n = sig.indices.length →
      args.length = sig.params.length + sig.indices.length →
      HasType env Γ s' (.ind I args) →
      HasType env
        (caseMotiveCtx Γ I sig (args.take sig.params.length))
        C (.sort i) →
      brs.length = sig.ctors.length →
      (∀ (c : Nat) (ctor : CtorSig) (br : Tm),
        lookupCtor sig c = some ctor →
        Tm.branch brs c = some br →
        HasType env Γ br
          (branchPi I c ctor (args.take sig.params.length) C)) →
      StepDepTyped env Γ (.ind I args) s s' →
      StepDepTyped env Γ
        (substMany ([s] ++ (args.drop sig.params.length).reverse) C)
        (.case I n s C brs)
        (.case I n s' C brs)

namespace StepDepTyped

theorem erase {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : StepDepCtx env t t' := by
  induction h with
  | beta => exact .ofStep (.beta _ _ _)
  | iota hlook hctor hlen hbr hn harity hroll hmotive hbrs hbranch hidx hargs =>
      exact StepDepCtx.ofStep (StepDep.iota _ _ _ _ _ _ _ _ _ hlook hctor hlen hbr)
  | appFun hf hftgt hu hsub ih => exact .appFun ih
  | appArg hf hu' hsub ih => exact .appArg ih
  | caseScrut hlook hn hlen hs' hmotive hbrs hbranch hsub ih => exact .caseScrut ih

theorem toConv {env : Env} {Γ : Ctx} {A t t' : Tm}
    (h : StepDepTyped env Γ A t t') : StepDepConv env t t' :=
  h.erase.toConv

end StepDepTyped

end Transport.Mltt.Dependent
