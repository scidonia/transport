import Transport.Mltt.BetaDep
import Transport.Mltt.BranchApply
import Transport.Mltt.BranchPiSubst
import Transport.Mltt.Conventions
import Transport.Mltt.ScopedSubst

set_option linter.deprecated false

/-!
# Signature-indexed iota and beta, and dependent branch application

`Transport.Mltt.BranchApply` types `applyMany br args` for a branch `br` known
to be typed at `branchPi …` in the old judgment `HasType`.  The general
constructor-iota rule, however, consumes a branch typed in `HasTypeDep`, and
`HasTypeDep` has no application rule of its own.  This file supplies the two
missing pieces and the step relation that needs them:

* `HasTypeDepFun` closes `HasTypeDep` under application of a typed argument;
* `branchApplyDep_hasType` is the dependent analogue of
  `branchApply_hasType`, with the branch typed in `HasTypeDepFun`;
* `StepDep env` is a signature-indexed step relation with the two reduction
  rules `iota` and `beta`.  Its `iota` constructor holds
  `lookupIndStrict env I = some sig`, `lookupCtor sig c = some ctor`,
  the full argument-length condition, and the branch lookup, and contracts
  `case I n (roll I c args) C brs` to
  `applyMany br (args.drop sig.params.length)`; its `beta` constructor
  contracts `app (lam A t) u` to `Tm.subst0 u t` unconditionally;
* `stepDep_iota_hasType` types that iota reduct at the case's own result type;
* `stepDep_beta_hasType` types the beta reduct at the application's type.

## The result-index convention

`HasTypeDep` is the union of the old `HasType` judgment and the dependent
rules.  Both `HasType.roll` and `HasTypeDep.rollDep` read a constructor's
result indices at the full argument list, `ctor.indices.map (substMany args)`
(see `docs/roll-convention.md`), so the old embedding and the dependent roll
agree on the result type of one and the same `roll`.

The two case rules still differ in their branch types: `HasType.case` is
restricted to nullary constructors and instantiates the motive at the `roll`
term, while `HasTypeDep.caseDep` types each branch as the `Π`-telescope
`branchPi …` over the constructor arguments.  `HasTypeDepFun` has no
conversion rule between those branch types, so `stepDep_iota_hasType` states
subject reduction for `caseDep` directly: its typing premises are the premises
of `HasTypeDep.rollDep` together with the branch and telescope-argument
typings.  The telescope-argument hypothesis is the same hypothesis
`branchApply_hasType` carries: the branch's `Π`-telescope is applied to
arguments whose types are the telescope entries instantiated at the earlier
arguments.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Subst
open Transport.Mltt.BranchApply

/-! ## Typing closed under application -/

/-- `HasTypeDep` closed under application of a typed argument.  The function
is typed in the new relation and the argument in `HasTypeDep`, which is what
the dependent case supplies for a constructor's field. -/
inductive HasTypeDepFun (env : Env) : Ctx → Tm → Tm → Prop
  | ofDep {Γ : Ctx} {t A : Tm} :
      HasTypeDep env Γ t A → HasTypeDepFun env Γ t A
  | app {Γ : Ctx} {f u A B : Tm} :
      HasTypeDepFun env Γ f (.pi A B) →
      HasTypeDep env Γ u A →
      HasTypeDepFun env Γ (.app f u) (Tm.subst0 u B)

/-! ## Applying the branch telescope -/

/-- Applying a suffix of the branch telescope to the corresponding arguments,
from a state already typed at `subst (substComp pre Tm.var)` of the remaining
telescope.  `pre` is the arguments already applied, `Ts` the remaining raw
telescope at depth `j`, and `ys` the remaining arguments.  This is
`BranchApply.applyMany_aux` with `HasTypeDepFun` in place of `HasType`. -/
theorem applyMany_aux_dep {env : Env} {Γ : Ctx} {I c : Nat} {ctor : CtorSig}
    {params : List Tm} {C : Tm} (br : Tm) :
    ∀ (Ts : List Tm) (j : Nat) (pre ys : List Tm),
      Ts = (branchRawTys I params.length ctor).drop j →
      pre.length = j →
      ys.length = Ts.length →
      HasTypeDepFun env Γ (applyMany br pre)
        (Tm.subst (substComp pre Tm.var) (branchPiAux I c ctor params j Ts C)) →
      (∀ (i : Nat) (a A : Tm), ys[i]? = some a →
          (branchTys I ctor params)[j + i]? = some A →
          HasTypeDep env Γ a
            (Tm.subst (substComp (pre ++ ys.take i) Tm.var) A)) →
      HasTypeDepFun env Γ (applyMany br (pre ++ ys))
        (Tm.subst (substComp (pre ++ ys) Tm.var)
          (branchPiAux I c ctor params (j + ys.length) (Ts.drop ys.length) C)) := by
  intro Ts j pre ys hTs hpre hlen hty hargs
  induction ys generalizing Ts j pre with
  | nil =>
      have hTs0 : Ts = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hTs0
      simpa [List.append_nil] using hty
  | cons a as ih =>
      cases Ts with
      | nil => simp at hlen
      | cons T Ts' =>
          have hjl : j < (branchRawTys I params.length ctor).length := by
            have h1 : ((branchRawTys I params.length ctor).drop j).length
                = (T :: Ts').length := by rw [hTs.symm]
            rw [List.length_drop] at h1
            simp only [List.length_cons] at h1
            omega
          have hd := List.drop_eq_getElem_cons
            (l := branchRawTys I params.length ctor) (i := j) hjl
          have heq : (branchRawTys I params.length ctor)[j] ::
                (branchRawTys I params.length ctor).drop (j + 1) = T :: Ts' :=
            hd.symm.trans hTs.symm
          injection heq with hT hTs'
          have hbtj : (branchTys I ctor params)[j]? =
              some (branchEntry params j T) := by
            rw [branchTys_getElem?]
            rw [List.getElem?_eq_getElem hjl]
            rw [hT]
            simp
          have hbt : (branchTys I ctor params)[j + 0]? =
              some (branchEntry params j T) := by
            simpa using hbtj
          have hdom : HasTypeDep env Γ a
              (Tm.subst (substComp pre Tm.var) (branchEntry params j T)) := by
            have h := hargs 0 a (branchEntry params j T) (by simp) hbt
            simpa [List.append_nil] using h
          have happ : HasTypeDepFun env Γ (.app (applyMany br pre) a)
              (Tm.subst0 a (Tm.subst (Tm.upSub (substComp pre Tm.var))
                (branchPiAux I c ctor params (j + 1) Ts' C))) := by
            refine HasTypeDepFun.app (env := env) (Γ := Γ) (f := applyMany br pre)
              (u := a)
              (A := Tm.subst (substComp pre Tm.var) (branchEntry params j T))
              (B := Tm.subst (Tm.upSub (substComp pre Tm.var))
                (branchPiAux I c ctor params (j + 1) Ts' C)) ?_ ?_
            · simpa [branchPiAux, Tm.subst] using hty
            · exact hdom
          have hty' : HasTypeDepFun env Γ (applyMany br (pre ++ [a]))
              (Tm.subst (substComp (pre ++ [a]) Tm.var)
                (branchPiAux I c ctor params (j + 1) Ts' C)) := by
            have hterm : applyMany br (pre ++ [a]) = .app (applyMany br pre) a := by
              rw [applyMany_append]
              rfl
            rw [hterm, substComp_append, ← subst0_upSub_substComp]
            exact happ
          have hpre' : (pre ++ [a]).length = j + 1 := by simp [hpre]
          have hlen' : as.length = Ts'.length := by
            simp only [List.length_cons] at hlen
            omega
          have hargs' : ∀ (i : Nat) (b A : Tm), as[i]? = some b →
              (branchTys I ctor params)[j + 1 + i]? = some A →
              HasTypeDep env Γ b
                (Tm.subst (substComp ((pre ++ [a]) ++ as.take i) Tm.var) A) := by
            intro i b A hb hA
            have hb' : (a :: as)[i + 1]? = some b := by simpa using hb
            have hA' : (branchTys I ctor params)[j + (i + 1)]? = some A := by
              rwa [show j + (i + 1) = j + 1 + i by omega]
            have h := hargs (i + 1) b A hb' hA'
            have htake : (a :: as).take (i + 1) = a :: as.take i := by simp
            rw [htake] at h
            rw [show pre ++ (a :: as.take i) = (pre ++ [a]) ++ as.take i by
              simp [List.append_assoc]] at h
            exact h
          have hres := ih Ts' (j + 1) (pre ++ [a]) hTs'.symm hpre' hlen' hty' hargs'
          rw [show j + 1 + as.length = j + (as.length + 1) by omega] at hres
          simpa [List.append_assoc, List.singleton_append, List.drop_succ_cons] using hres

/-- Applying a dependent branch to the constructor arguments: each argument is
typed at its telescope entry instantiated at the earlier arguments, and the
result is the branch codomain instantiated at all the arguments. -/
theorem branchApplyDep_hasType {env : Env} {Γ : Ctx} {I c : Nat}
    {ctor : CtorSig} {params : List Tm} {C : Tm} {br : Tm} {args : List Tm}
    (hbr : HasTypeDepFun env Γ br (branchPi I c ctor params C))
    (hargs : ∀ (i : Nat) (a A : Tm),
      args[i]? = some a →
      (branchTys I ctor params)[i]? = some A →
      HasTypeDep env Γ a (substMany (args.take i).reverse A))
    (hlen : args.length = (branchTys I ctor params).length) :
    HasTypeDepFun env Γ (applyMany br args)
      (substMany args.reverse (branchTy I c ctor params C)) := by
  have hty₀ : HasTypeDepFun env Γ br
      (Tm.subst (substComp ([] : List Tm) Tm.var)
        (branchPiAux I c ctor params 0
          (branchRawTys I params.length ctor) C)) := by
    show HasTypeDepFun env Γ br
      (Tm.subst Tm.var
        (branchPiAux I c ctor params 0
          (branchRawTys I params.length ctor) C))
    rw [subst_var]
    exact hbr
  have hargs' : ∀ (i : Nat) (a A : Tm), args[i]? = some a →
      (branchTys I ctor params)[0 + i]? = some A →
      HasTypeDep env Γ a
        (Tm.subst (substComp ([] ++ args.take i) Tm.var) A) := by
    intro i a A ha hA
    have hAs : (branchTys I ctor params)[i]? = some A := by simpa using hA
    have h := hargs i a A ha hAs
    show HasTypeDep env Γ a (Tm.subst (substComp (args.take i) Tm.var) A)
    rw [substComp_id]
    exact h
  have hres := applyMany_aux_dep (I := I) (c := c) (ctor := ctor)
    (params := params) (C := C) br
    (branchRawTys I params.length ctor) 0 [] args rfl rfl
    (by rw [hlen, branchTys_length]) hty₀ hargs'
  have hlen' : args.length = (branchRawTys I params.length ctor).length :=
    hlen.trans (branchTys_length I ctor params)
  have hfinal : Tm.subst (substComp ([] ++ args) Tm.var)
      (branchPiAux I c ctor params (0 + args.length)
        ((branchRawTys I params.length ctor).drop args.length) C)
      = substMany args.reverse (branchTy I c ctor params C) := by
    rw [hlen', substComp_id, substMany_eq_subst]
    simp [branchPiAux]
  rw [hfinal] at hres
  simpa using hres

/-! ## The signature-indexed step relation -/

/-- One signature-indexed step: either the iota rule, or beta contraction of a
lambda application.  In the iota rule a case whose scrutinee is a `roll`
reduces to the branch selected by the constructor index, applied to the
constructor's non-parameter arguments.  Unlike `StepConv.caseIota` the iota
rule carries the family signature and the full argument-length condition, so
the drop index `sig.params.length` is the data-parameter count of the family
rather than the family's index count.  The beta rule is the usual
contraction of an application whose function is a lambda. -/
inductive StepDep (env : Env) : Tm → Tm → Prop
  | iota (I n c : Nat) (sig : IndSig) (ctor : CtorSig) (args : List Tm)
      (C : Tm) (brs : List Tm) (br : Tm) :
      lookupIndStrict env I = some sig →
      lookupCtor sig c = some ctor →
      args.length =
        sig.params.length + ctor.paramTys.length + ctor.recArgs.length →
      Tm.branch brs c = some br →
      StepDep env (.case I n (.roll I c args) C brs)
        (applyMany br (args.drop sig.params.length))
  | beta (A t u : Tm) :
      StepDep env (.app (.lam A t) u) (Tm.subst0 u t)

/-! ## The iota result type

The branch codomain `branchTy` is read at telescope depth
`L = paramTys.length + recArgs.length`, so applying the telescope substitutes
the constructor argument list into it.  The lemmas below compute that
substitution: the roll's argument list is the applied list, and the branch
tail's index list is the constructor's result-index list instantiated at the
whole argument list.
-/

/-- The range-indexed argument list, substituted positionally, is the list. -/
theorem range_map_substFun : ∀ (xs : List Tm),
    (List.range xs.length).map (fun k => substFun xs k) = xs
  | [] => rfl
  | a :: as => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : substFun (a :: as) 0 = a := by simp [substFun]
      rw [h0]
      have hstep : ∀ k, substFun (a :: as) (Nat.succ k) = substFun as k := by
        intro k
        cases hk : as[k]? with
        | none =>
            simp only [substFun, List.getElem?_cons_succ, hk, List.length_cons]
            congr 1
            omega
        | some u =>
            simp only [substFun, List.getElem?_cons_succ, hk]
      rw [show (List.range as.length).map ((fun k => substFun (a :: as) k) ∘ Nat.succ)
          = (List.range as.length).map (fun k => substFun as k) from by
        apply List.map_congr_left
        intro k _
        exact hstep k]
      rw [range_map_substFun as]

/-- Substituting a list into a variable is the list's entry substitution. -/
theorem substMany_var (xs : List Tm) (k : Nat) :
    substMany xs (Tm.var k) = substFun xs k := by
  cases h : xs[k]? with
  | some u => simp [substMany, Tm.subst, substFun, h]
  | none => simp [substMany, Tm.subst, substFun, h]

/-- The branch variables, substituted by a list of the same length, are the
reversed list. -/
theorem branchVars_map_substMany (L : Nat) (xs : List Tm) (hlen : xs.length = L) :
    (branchVars L).map (substMany xs) = xs.reverse := by
  unfold branchVars
  rw [List.map_map, List.map_reverse]
  have h : (List.range L).map ((substMany xs) ∘ Tm.var) = xs := by
    rw [← hlen]
    have hfun : ((substMany xs) ∘ Tm.var) = (fun k => substFun xs k) := by
      funext k
      exact substMany_var xs k
    rw [hfun]
    exact range_map_substFun xs
  rw [h]

/-- The `i`-th branch variable is the variable `L - 1 - i`. -/
theorem branchVars_getElem? {L j : Nat} (hj : j < L) :
    (branchVars L)[j]? = some (Tm.var (L - 1 - j)) := by
  unfold branchVars
  rw [List.getElem?_map,
    List.getElem?_reverse' (i := j) (j := L - 1 - j) (by
      rw [List.length_range]; omega)]
  rw [List.getElem?_range (i := L - 1 - j) (n := L) (by omega)]
  rfl

/-- Substituting a list of length `L` after a shift by `L` removes the shift. -/
theorem substMany_substMany_shift {X Z : List Tm} {L m : Nat} {C : Tm}
    (hX : X.length = L) (hZ : Z.length = m) :
    substMany X (substMany Z (Tm.shift L m C)) = substMany (Z.map (substMany X)) C := by
  rw [substMany_eq_subst, substMany_eq_subst, Subst.subst_subst, substMany_eq_subst,
    Tm.shift, Weaken.subst_rename]
  congr 1
  funext x
  by_cases hx : x < m
  · rw [Tm.shiftSub, if_pos hx]
    have hxZ : x < Z.length := by omega
    have hZx : Z[x]? = some (Z[x]'(hxZ)) := List.getElem?_eq_getElem hxZ
    have hmapx : (Z.map (substMany X))[x]? = some (substMany X (Z[x]'(hxZ))) := by
      rw [List.getElem?_map, hZx]
      rfl
    simp only [substFun, hZx, hmapx]
    rfl
  · rw [Tm.shiftSub, if_neg hx]
    have hZx : Z[x + L]? = none := List.getElem?_eq_none (by omega)
    have hZxn : Z[x]? = none := List.getElem?_eq_none (by omega)
    have hmapx : (Z.map (substMany X))[x]? = none := by
      rw [List.getElem?_map, hZxn]
      rfl
    have hXx : X[x + L - m]? = none := List.getElem?_eq_none (by omega)
    have h1 : substFun Z (x + L) = Tm.var (x + L - m) := by
      simp only [substFun, hZx]
      rw [hZ]
    have h2 : Tm.subst (substFun X) (Tm.var (x + L - m)) = Tm.var (x - m) := by
      simp only [Tm.subst, substFun, hXx]
      rw [hX]
      congr 1
      omega
    have h3 : substFun (Z.map (substMany X)) x = Tm.var (x - m) := by
      simp only [substFun, hmapx]
      rw [List.length_map, hZ]
    rw [h1, h2, h3]

/-- A branch-telescope entry, substituted by the arguments already applied,
is the raw entry substituted by the whole argument list.  Only the variables
below the full argument length of the entry are inspected. -/
theorem substMany_substMany_entry {ctor : CtorSig} {P : Nat}
    {args : List Tm} {d : Tm}
    (hlen : args.length = P + ctor.paramTys.length + ctor.recArgs.length)
    (hd : WellScoped (P + ctor.paramTys.length + ctor.recArgs.length) d) :
    substMany (args.drop P).reverse
      (substMany ((args.take P).map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)) d)
      = substMany args d := by
  have hPle : P ≤ args.length := by omega
  have hPtake : (args.take P).length = P := by
    rw [List.length_take, Nat.min_eq_left hPle]
  have hXlen : (args.drop P).reverse.length =
      ctor.paramTys.length + ctor.recArgs.length := by
    rw [List.length_reverse, List.length_drop]
    omega
  rw [substMany_eq_subst, substMany_eq_subst, substMany_eq_subst, Subst.subst_subst]
  apply Scoped.subst_congr_of_wellScoped hd
  intro x hx
  by_cases hxP : x < P
  · -- the entry is a shifted data parameter
    have hxT : x < (args.take P).length := by rw [hPtake]; exact hxP
    have hxargs : x < args.length := by omega
    have hys : ((args.take P).map
          (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
          ++ branchVars (ctor.paramTys.length + ctor.recArgs.length))[x]? =
        some (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0
          (args[x]'(hxargs))) := by
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hxT)]
      rw [List.getElem?_map, List.getElem?_eq_getElem hxT, List.getElem_take]
      rfl
    have h1 : substFun ((args.take P).map
          (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
          ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)) x =
        Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0 (args[x]'(hxargs)) := by
      simp only [substFun, hys]
    have h2 : Tm.subst (substFun (args.drop P).reverse)
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0 (args[x]'(hxargs))) =
        args[x]'(hxargs) := by
      rw [show ctor.paramTys.length + ctor.recArgs.length
          = (args.drop P).reverse.length by omega]
      exact substMany_shift_self _ _
    have h3 : substFun args x = args[x]'(hxargs) := by
      simp only [substFun, List.getElem?_eq_getElem hxargs]
    rw [h1, h2, h3]
  · -- the entry is a branch variable, read at the argument taken
    have hxge : P ≤ x := by omega
    have hxargs : x < args.length := by omega
    have hxL : x - P < ctor.paramTys.length + ctor.recArgs.length := by omega
    have hys : ((args.take P).map
          (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
          ++ branchVars (ctor.paramTys.length + ctor.recArgs.length))[x]? =
        some (Tm.var (ctor.paramTys.length + ctor.recArgs.length - 1 - (x - P))) := by
      rw [List.getElem?_append_right (by rw [List.length_map, hPtake]; omega)]
      simp only [List.length_map, hPtake]
      exact branchVars_getElem? hxL
    have h1 : substFun ((args.take P).map
          (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
          ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)) x =
        Tm.var (ctor.paramTys.length + ctor.recArgs.length - 1 - (x - P)) := by
      simp only [substFun, hys]
    have hXget : (args.drop P).reverse[
          ctor.paramTys.length + ctor.recArgs.length - 1 - (x - P)]? =
        some ((args.drop P)[x - P]'(by rw [List.length_drop]; omega)) := by
      rw [List.getElem?_reverse'
        (i := ctor.paramTys.length + ctor.recArgs.length - 1 - (x - P))
        (j := x - P) (by rw [List.length_drop]; omega)]
      exact List.getElem?_eq_getElem (by rw [List.length_drop]; omega)
    have h2 : Tm.subst (substFun (args.drop P).reverse)
        (Tm.var (ctor.paramTys.length + ctor.recArgs.length - 1 - (x - P))) =
        (args.drop P)[x - P]'(by rw [List.length_drop]; omega) := by
      simp only [Tm.subst, substFun, hXget]
    have h3 : substFun args x =
        (args.drop P)[x - P]'(by rw [List.length_drop]; omega) := by
      have hget : args[x]? =
          some ((args.drop P)[x - P]'(by rw [List.length_drop]; omega)) := by
        rw [List.getElem?_eq_getElem hxargs]
        congr 1
        rw [List.getElem_drop]
        congr 1
        omega
      simp only [substFun, hget]
    rw [h1, h2, h3]

/-- The applied branch-telescope argument list is the constructor argument
list. -/
theorem branchTyArgs_map_substMany {ctor : CtorSig} {P : Nat}
    {args : List Tm}
    (hlen : args.length = P + ctor.paramTys.length + ctor.recArgs.length) :
    ((args.take P).map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)).map
        (substMany (args.drop P).reverse) = args := by
  have hXlen : (args.drop P).reverse.length =
      ctor.paramTys.length + ctor.recArgs.length := by
    rw [List.length_reverse, List.length_drop]
    omega
  rw [List.map_append]
  have hp : ((args.take P).map
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)).map
        (substMany (args.drop P).reverse) = args.take P := by
    rw [List.map_map]
    have hstep : ∀ p ∈ args.take P,
        (substMany (args.drop P).reverse
          ∘ Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0) p = id p := by
      intro p _
      show substMany (args.drop P).reverse
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0 p) = p
      rw [show ctor.paramTys.length + ctor.recArgs.length
          = (args.drop P).reverse.length by omega]
      exact substMany_shift_self _ _
    simpa using List.map_congr_left hstep
  have hb : (branchVars (ctor.paramTys.length + ctor.recArgs.length)).map
        (substMany (args.drop P).reverse) = args.drop P := by
    rw [branchVars_map_substMany _ _ hXlen]
    exact List.reverse_reverse _
  rw [hp, hb, List.take_append_drop]

/-- Substituting the constructor arguments into `branchTy` gives the case
result type of the full-argument convention. -/
theorem substMany_branchTy_iota {I c P : Nat} {ctor : CtorSig} {args : List Tm}
    {C : Tm}
    (hlen : args.length = P + ctor.paramTys.length + ctor.recArgs.length)
    (hidx : ∀ d ∈ ctor.indices,
      WellScoped (P + ctor.paramTys.length + ctor.recArgs.length) d) :
    substMany (args.drop P).reverse (branchTy I c ctor (args.take P) C)
      = substMany ([Tm.roll I c args] ++
          (ctor.indices.map (substMany args)).reverse) C := by
  have hXlen : (args.drop P).reverse.length =
      ctor.paramTys.length + ctor.recArgs.length := by
    rw [List.length_reverse, List.length_drop]
    omega
  have hZlen : ([Tm.roll I c ((args.take P).map
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length))] ++
      (ctor.indices.map (substMany ((args.take P).map
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)))).reverse).length
      = ctor.indices.length + 1 := by
    simp
  simp only [branchTy]
  rw [substMany_substMany_shift (X := (args.drop P).reverse)
    (L := ctor.paramTys.length + ctor.recArgs.length)
    (m := ctor.indices.length + 1) hXlen hZlen]
  have hmap : ([Tm.roll I c ((args.take P).map
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length))] ++
      (ctor.indices.map (substMany ((args.take P).map
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0)
        ++ branchVars (ctor.paramTys.length + ctor.recArgs.length)))).reverse).map
        (substMany (args.drop P).reverse)
      = [Tm.roll I c args] ++ (ctor.indices.map (substMany args)).reverse := by
    rw [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
      List.singleton_append]
    congr 1
    · rw [substMany_eq_subst, Tm.subst]
      exact congrArg (Tm.roll I c) (branchTyArgs_map_substMany hlen)
    · rw [List.map_reverse, List.map_map]
      congr 1
      apply List.map_congr_left
      intro d hd
      exact substMany_substMany_entry hlen (hidx d hd)
  rw [hmap]

/-! ## Subject reduction for the general iota rule -/

/-- The iota reduct of a dependent case is typed at the case's own result
type, in the full-argument (`rollDep`) convention.  The case's branch and
telescope-argument typings, and the scrutinee's `roll` typing at `substMany
args`, are supplied as hypotheses; the theorem returns both the case typing
and the reduct typing at the same type. -/
theorem stepDep_iota_hasType
    {env : Env} {Γ : Ctx} {I n c : Nat} {sig : IndSig} {ctor : CtorSig}
    {args : List Tm} {C : Tm} {brs : List Tm} {br : Tm} {i : Nat}
    (hlook : lookupIndStrict env I = some sig)
    (hctor : lookupCtor sig c = some ctor)
    (hlen : args.length =
      sig.params.length + ctor.paramTys.length + ctor.recArgs.length)
    (hbr : Tm.branch brs c = some br)
    (hn : n = sig.indices.length)
    (harity : ctor.indices.length = sig.indices.length)
    (hroll : HasTypeDep env Γ (.roll I c args)
      (.ind I (args.take sig.params.length ++ ctor.indices.map (substMany args))))
    (hmotive : HasTypeDep env
      (caseMotiveCtx Γ I sig (args.take sig.params.length)) C (.sort i))
    (hbrs : brs.length = sig.ctors.length)
    (hbranch : ∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
      lookupCtor sig c' = some ctor' →
      Tm.branch brs c' = some br' →
      HasTypeDep env Γ br'
        (branchPi I c' ctor' (args.take sig.params.length) C))
    (hidx : ∀ d ∈ ctor.indices,
      WellScoped (sig.params.length + ctor.paramTys.length + ctor.recArgs.length) d)
    (hargs : ∀ (k : Nat) (a A : Tm),
      (args.drop sig.params.length)[k]? = some a →
      (branchTys I ctor (args.take sig.params.length))[k]? = some A →
      HasTypeDep env Γ a
        (substMany ((args.drop sig.params.length).take k).reverse A)) :
    HasTypeDep env Γ (.case I n (.roll I c args) C brs)
        (substMany ([.roll I c args] ++
          (ctor.indices.map (substMany args)).reverse) C) ∧
      HasTypeDepFun env Γ (applyMany br (args.drop sig.params.length))
        (substMany ([.roll I c args] ++
          (ctor.indices.map (substMany args)).reverse) C) := by
  have hPex : (args.take sig.params.length).length = sig.params.length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have htake : (args.take sig.params.length
        ++ ctor.indices.map (substMany args)).take sig.params.length
      = args.take sig.params.length := List.take_left' hPex
  have hdrop : (args.take sig.params.length
        ++ ctor.indices.map (substMany args)).drop sig.params.length
      = ctor.indices.map (substMany args) := List.drop_left' hPex
  constructor
  · have hlenInd : (args.take sig.params.length
          ++ ctor.indices.map (substMany args)).length
        = sig.params.length + sig.indices.length := by
      rw [List.length_append, List.length_map, List.length_take,
        Nat.min_eq_left (by omega), harity]
    have hmotive' : HasTypeDep env (caseMotiveCtx Γ I sig
          ((args.take sig.params.length
            ++ ctor.indices.map (substMany args)).take sig.params.length))
          C (.sort i) := by
      simpa [htake] using hmotive
    have hbranch' : ∀ (c' : Nat) (ctor' : CtorSig) (br' : Tm),
        lookupCtor sig c' = some ctor' →
        Tm.branch brs c' = some br' →
        HasTypeDep env Γ br' (branchPi I c' ctor'
          ((args.take sig.params.length
            ++ ctor.indices.map (substMany args)).take sig.params.length) C) := by
      intro c' ctor' br' hc' hb'
      simpa [htake] using hbranch c' ctor' br' hc' hb'
    have hcase := HasTypeDep.caseDep Γ I n sig (.roll I c args) C brs i
      (args.take sig.params.length ++ ctor.indices.map (substMany args))
      hlook hn hlenInd hroll hmotive' hbrs hbranch'
    rwa [hdrop] at hcase
  · have hlenTail : (args.drop sig.params.length).length =
        (branchTys I ctor (args.take sig.params.length)).length := by
      rw [branchTys_length, List.length_drop]
      simp [branchRawTys]
      omega
    have hmain := branchApplyDep_hasType (I := I) (c := c) (ctor := ctor)
      (params := args.take sig.params.length) (C := C) (br := br)
      (args := args.drop sig.params.length)
      (HasTypeDepFun.ofDep (hbranch c ctor br hctor hbr)) hargs hlenTail
    rw [substMany_branchTy_iota hlen hidx] at hmain
    exact hmain

/-! ## Subject reduction for the beta rule -/

/-- Beta contraction preserves dependent typing: the beta reduct of a
well-typed application of a lambda is typed at the application's own type.
The environment invariants are the same premises the general substitution
theorem of `Transport.Mltt.BetaDep` carries, since no `HasTypeDep` rule
constrains the environment. -/
theorem stepDep_beta_hasType {env : Env} {Γ : Ctx} {A t u B : Tm}
  (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
  (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
  (h : HasTypeDep env Γ (.app (.lam A t) u) B) :
  HasTypeDep env Γ (Tm.subst0 u t) B :=
  Transport.Mltt.BetaDep.betaDep_preserves_hasType hEnv hFull hArity hOrder h

/-! ## A non-vacuity witness

`Unit_sig`'s single constructor carries one parameter argument `A : sort 1`.
The case `case 0 0 (roll 0 0 [sort 0]) (sort 1) [λ (A : sort 1). sort 0]` is
typed by `HasTypeDep.caseDep`, and its signature-indexed iota reduct
`(λ (A : sort 1). sort 0) (sort 0)` is typed at the same type `sort 1`. -/

/-- The single branch: a `λ`-abstraction over the constructor parameter. -/
def unitIotaBrs : List Tm := [.lam (.sort 1) (.sort 0)]

/-- The branch telescope of `Unit_sig`'s constructor, read at the parameters. -/
theorem unitIota_branchTys :
    branchTys 0 (Unit_sig.ctors[0]) ([] : List Tm) = [.sort 1] := by
  simp [branchTys, branchTysAux, branchRawTys, branchEntry, branchDepthSub,
    branchVars, substMany, Tm.subst, Unit_sig]

/-- The general iota step is not vacuous: this typed case reduces to a typed
application at the same type. -/
theorem stepDep_iota_unit :
    HasTypeDep [Unit_sig] []
        (.case 0 0 (.roll 0 0 [.sort 0]) (.sort 1) unitIotaBrs) (.sort 1) ∧
      HasTypeDepFun [Unit_sig] []
        (.app (.lam (.sort 1) (.sort 0)) (.sort 0)) (.sort 1) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  have hctor : lookupCtor Unit_sig 0 = some (Unit_sig.ctors[0]) := by
    simp [lookupCtor, lookup, Unit_sig]
  have hbr : Tm.branch unitIotaBrs 0 = some (.lam (.sort 1) (.sort 0)) := by
    simp [unitIotaBrs, Tm.branch]
  have htake0 : (([.sort 0] : List Tm).take Unit_sig.params.length) = [] := by
    simp [Unit_sig]
  have hargs : ∀ (k : Nat) (a A : Tm),
      (List.drop Unit_sig.params.length [.sort 0])[k]? = some a →
      (branchTys 0 (Unit_sig.ctors[0])
        (([.sort 0] : List Tm).take Unit_sig.params.length))[k]? = some A →
      HasTypeDep [Unit_sig] [] a
        (substMany (List.take k
          (List.drop Unit_sig.params.length [.sort 0])).reverse A) := by
    intro k a A ha hA
    cases k with
    | zero =>
        simp only [Unit_sig, List.length_nil, List.drop_zero,
          List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        rw [htake0, unitIota_branchTys] at hA
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        simpa [substMany, Tm.subst] using
          (HasTypeDep.sort (env := [Unit_sig]) (Γ := []) 0)
    | succ k =>
        simp only [Unit_sig, List.length_nil, List.drop_zero,
          List.getElem?_cons_succ] at ha
        simp at ha
  obtain ⟨hcase, hred⟩ := stepDep_iota_hasType
    (hlook := hlook) (hctor := hctor)
    (hlen := by simp [Unit_sig]) (hbr := hbr) (hn := rfl)
    (harity := by simp [Unit_sig])
    (hroll := unitVal_hasTypeDep)
    (hmotive := HasTypeDep.sort (env := [Unit_sig])
      (Γ := caseMotiveCtx [] 0 Unit_sig ([] : List Tm)) 1)
    (hbrs := by simp [unitIotaBrs, Unit_sig])
    (hbranch := by
      intro c' ctor' br' hc' hb'
      cases c' with
      | zero =>
          rw [hctor] at hc'
          injection hc' with hc'
          subst hc'
          rw [hbr] at hb'
          injection hb' with hb'
          subst hb'
          simpa [branchPi, branchPiAux, branchRawTys, branchTy, branchVars,
            branchEntry, branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
            Tm.shiftSub, List.take, Unit_sig] using
            (HasTypeDep.lam (env := [Unit_sig]) (Γ := []) (.sort 1) (.sort 0)
              (.sort 1) 2 (HasTypeDep.sort [] 1) (HasTypeDep.sort [.sort 1] 0))
      | succ c'' => simp [lookupCtor, lookup, Unit_sig] at hc')
    (hidx := by intro d hd; simp [Unit_sig] at hd)
    (hargs := hargs)
  refine ⟨?_, ?_⟩
  · simpa [Unit_sig, substMany, Tm.subst] using hcase
  · simpa [Unit_sig, substMany, Tm.subst, applyMany] using hred

end Transport.Mltt.Dependent
