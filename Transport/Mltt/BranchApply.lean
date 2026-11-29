import Transport.Mltt.Dependent
import Transport.Mltt.Subst

/-!
# Applying a dependent branch to its constructor arguments

`branchPi` is the type of a dependent case branch: a `Π`-telescope over the
constructor argument telescope, whose entries are read at the depths of their
own binders and whose codomain is `branchTy`.  A branch is used at a
constructor by applying it left to right to the constructor arguments.

`applyMany` is that left-to-right application.  `substComp` records the
substitution a list of arguments induces on the remaining telescope, and
`substComp_id` identifies the full substitution with `substMany` of the
reversed argument list.

The typing theorem is `branchApply_hasType`.  Its statement is the true one
for this telescope, and it differs from the naive reading in two places.  The
`i`-th argument is typed at the corresponding telescope entry *instantiated at
the earlier arguments*, `substMany (args.take i).reverse A`, rather than at the
entry read under the telescope binders: the head entry at depth `i` mentions
the `i` earlier arguments as variables, and applying the branch replaces those
variables by the earlier argument terms.  And the result is `branchTy`
instantiated at all the arguments, `substMany args.reverse (branchTy …)`:
`branchTy` is the codomain read at telescope depth `L`, so applying the
telescope removes the shift that reading introduced.

Telescope application substitutes the binders outermost-first, while
`substMany` reads its list newest-first, which is why the instantiation is the
reverse of the application order.
-/

namespace Transport.Mltt.BranchApply

open Transport.Mltt
open Transport.Mltt.Dependent
open Transport.Mltt.Weaken
open Transport.Mltt.Subst

/-- Apply arguments left to right: `applyMany f [a, b] = (f a) b`. -/
def applyMany : Tm → List Tm → Tm
  | t, [] => t
  | t, a :: as => applyMany (.app t a) as

/-- Applying a concatenated list is applying the two lists in turn. -/
theorem applyMany_append (t : Tm) (l₁ l₂ : List Tm) :
    applyMany t (l₁ ++ l₂) = applyMany (applyMany t l₁) l₂ := by
  induction l₁ generalizing t with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, applyMany, ih]

/-- The substitution composed by applying a list of arguments in order. -/
def substComp : List Tm → (Nat → Tm) → Nat → Tm
  | [], Φ => Φ
  | a :: as, Φ =>
      substComp as (fun x => Tm.subst (substFun [a]) (Tm.upSub Φ x))

/-- Composing the substitutions of two consecutive argument lists. -/
theorem substComp_append (l₁ l₂ : List Tm) (Φ : Nat → Tm) :
    substComp (l₁ ++ l₂) Φ = substComp l₂ (substComp l₁ Φ) := by
  induction l₁ generalizing Φ with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, substComp, ih]

/-- The empty telescopic substitution is the identity. -/
theorem substFun_nil : substFun ([] : List Tm) = Tm.var := by
  funext x
  simp [substFun]

/-- A one-element telescopic substitution undoes a shift past one binder. -/
theorem substFun_single_shift (a t : Tm) :
    Tm.subst (substFun [a]) (Tm.shift 1 0 t) = t := by
  rw [Tm.shift, subst_rename t (substFun [a]) (Tm.shiftSub 1 0)]
  have hfun : (fun x => substFun [a] (Tm.shiftSub 1 0 x)) = Tm.var := by
    funext x
    simp [Tm.shiftSub, substFun]
  rw [hfun]
  exact subst_var t

/-- Lifting a one-element substitution under a binder prepends that element. -/
theorem substFun_cons_upSub (a : Tm) (L : List Tm) :
    (fun x => Tm.subst (substFun [a]) (Tm.upSub (substFun L) x))
      = substFun (a :: L) := by
  funext x
  cases x with
  | zero =>
      simp [Tm.upSub, substFun, Tm.subst]
  | succ y =>
      simp only [Tm.upSub]
      rw [substFun_single_shift]
      simp [substFun, List.getElem?_cons_succ, Nat.succ_sub_succ]

/-- The composite substitution in terms of `substFun`. -/
theorem substComp_substFun (as : List Tm) (L : List Tm) :
    substComp as (substFun L) = substFun (as.reverse ++ L) := by
  induction as generalizing L with
  | nil => rfl
  | cons a as ih =>
      simp only [substComp]
      rw [substFun_cons_upSub]
      rw [ih (a :: L)]
      simp [List.reverse_cons, List.append_assoc]

/-- Applying the arguments `as` composes the substitution `substFun as.reverse`. -/
theorem substComp_id (as : List Tm) :
    substComp as Tm.var = substFun as.reverse := by
  rw [← substFun_nil]
  rw [substComp_substFun, List.append_nil]

/-- Applying one argument to a substituted telescope body composes the
substitution with the argument. -/
theorem subst0_upSub_substComp (a : Tm) (Ψ : Nat → Tm) (X : Tm) :
    Tm.subst0 a (Tm.subst (Tm.upSub Ψ) X) = Tm.subst (substComp [a] Ψ) X := by
  rw [subst0_eq_substMany, substMany_eq_subst,
    subst_subst (substFun [a]) (Tm.upSub Ψ) X]
  rfl

/-! ## Reading the branch telescope by index -/

/-- `branchTysAux` is the same length as the raw telescope. -/
theorem branchTysAux_length (params : List Tm) (j : Nat) (Ts : List Tm) :
    (branchTysAux params j Ts).length = Ts.length := by
  induction Ts generalizing j with
  | nil => rfl
  | cons T Ts ih => simp [branchTysAux, ih]

/-- `branchTys` is the same length as the raw telescope. -/
theorem branchTys_length (I : Nat) (ctor : CtorSig) (params : List Tm) :
    (branchTys I ctor params).length =
      (branchRawTys I params.length ctor).length := by
  unfold branchTys
  rw [branchTysAux_length]

/-- The entry at position `i` of the read telescope is the raw entry read at
depth `j + i`. -/
theorem branchTysAux_getElem? (params : List Tm) (j : Nat) (Ts : List Tm) (i : Nat) :
    (branchTysAux params j Ts)[i]? =
      (Ts[i]?).map (branchEntry params (j + i)) := by
  induction Ts generalizing j i with
  | nil => simp [branchTysAux]
  | cons T Ts ih =>
      cases i with
      | zero => simp [branchTysAux]
      | succ i =>
          simp only [branchTysAux, List.getElem?_cons_succ]
          rw [ih (j + 1) i]
          rw [show j + 1 + i = j + (i + 1) by omega]

/-- The entry at position `i` of `branchTys` is the raw entry read at depth
`i`. -/
theorem branchTys_getElem? (I : Nat) (ctor : CtorSig) (params : List Tm) (i : Nat) :
    (branchTys I ctor params)[i]? =
      ((branchRawTys I params.length ctor)[i]?).map (branchEntry params i) := by
  unfold branchTys
  rw [branchTysAux_getElem?]
  simp only [Nat.zero_add]

/-! ## The typing theorem -/

/-- Applying a suffix of the branch telescope to the corresponding arguments,
from a state already typed at `subst (substComp pre Tm.var)` of the remaining
telescope.  `pre` is the arguments already applied, `Ts` the remaining raw
telescope at depth `j`, and `ys` the remaining arguments. -/
theorem applyMany_aux {env : Env} {Γ : Ctx} {I c : Nat} {ctor : CtorSig}
    {params : List Tm} {C : Tm} (br : Tm) :
    ∀ (Ts : List Tm) (j : Nat) (pre ys : List Tm),
      Ts = (branchRawTys I params.length ctor).drop j →
      pre.length = j →
      ys.length = Ts.length →
      HasType env Γ (applyMany br pre)
        (Tm.subst (substComp pre Tm.var) (branchPiAux I c ctor params j Ts C)) →
      (∀ (i : Nat) (a A : Tm), ys[i]? = some a →
          (branchTys I ctor params)[j + i]? = some A →
          HasType env Γ a
            (Tm.subst (substComp (pre ++ ys.take i) Tm.var) A)) →
      HasType env Γ (applyMany br (pre ++ ys))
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
          -- Locate the entries: `j < ‖raw‖`, `T = raw[j]`, `Ts' = raw.drop (j+1)`.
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
          -- The head entry of `branchTys` is the head domain.
          have hbtj : (branchTys I ctor params)[j]? =
              some (branchEntry params j T) := by
            rw [branchTys_getElem?]
            rw [List.getElem?_eq_getElem hjl]
            rw [hT]
            simp
          have hbt : (branchTys I ctor params)[j + 0]? =
              some (branchEntry params j T) := by
            simpa using hbtj
          have hdom : HasType env Γ a
              (Tm.subst (substComp pre Tm.var) (branchEntry params j T)) := by
            have h := hargs 0 a (branchEntry params j T) (by simp) hbt
            simpa [List.append_nil] using h
          -- Apply the head argument.
          have happ : HasType env Γ (.app (applyMany br pre) a)
              (Tm.subst0 a (Tm.subst (Tm.upSub (substComp pre Tm.var))
                (branchPiAux I c ctor params (j + 1) Ts' C))) := by
            refine HasType.app (env := env) (Γ := Γ) (t := applyMany br pre)
              (u := a)
              (A := Tm.subst (substComp pre Tm.var) (branchEntry params j T))
              (B := Tm.subst (Tm.upSub (substComp pre Tm.var))
                (branchPiAux I c ctor params (j + 1) Ts' C)) ?_ ?_
            · simpa [branchPiAux, Tm.subst] using hty
            · exact hdom
          have hty' : HasType env Γ (applyMany br (pre ++ [a]))
              (Tm.subst (substComp (pre ++ [a]) Tm.var)
                (branchPiAux I c ctor params (j + 1) Ts' C)) := by
            have hterm : applyMany br (pre ++ [a]) = .app (applyMany br pre) a := by
              rw [applyMany_append]
              rfl
            rw [hterm, substComp_append, ← subst0_upSub_substComp]
            exact happ
          -- Reindex the remaining argument hypothesis.
          have hpre' : (pre ++ [a]).length = j + 1 := by simp [hpre]
          have hlen' : as.length = Ts'.length := by
            simp only [List.length_cons] at hlen
            omega
          have hargs' : ∀ (i : Nat) (b A : Tm), as[i]? = some b →
              (branchTys I ctor params)[j + 1 + i]? = some A →
              HasType env Γ b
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
theorem branchApply_hasType {env : Env} {Γ : Ctx} {I c : Nat}
    {ctor : CtorSig} {params : List Tm} {C : Tm} {br : Tm} {args : List Tm}
    (hbr : HasType env Γ br (branchPi I c ctor params C))
    (hargs : ∀ (i : Nat) (a A : Tm),
      args[i]? = some a →
      (branchTys I ctor params)[i]? = some A →
      HasType env Γ a (substMany (args.take i).reverse A))
    (hlen : args.length = (branchTys I ctor params).length) :
    HasType env Γ (applyMany br args)
      (substMany args.reverse (branchTy I c ctor params C)) := by
  have hty₀ : HasType env Γ br
      (Tm.subst (substComp ([] : List Tm) Tm.var)
        (branchPiAux I c ctor params 0
          (branchRawTys I params.length ctor) C)) := by
    show HasType env Γ br
      (Tm.subst Tm.var
        (branchPiAux I c ctor params 0
          (branchRawTys I params.length ctor) C))
    rw [subst_var]
    exact hbr
  have hargs' : ∀ (i : Nat) (a A : Tm), args[i]? = some a →
      (branchTys I ctor params)[0 + i]? = some A →
      HasType env Γ a
        (Tm.subst (substComp ([] ++ args.take i) Tm.var) A) := by
    intro i a A ha hA
    have hAs : (branchTys I ctor params)[i]? = some A := by simpa using hA
    have h := hargs i a A ha hAs
    show HasType env Γ a (Tm.subst (substComp (args.take i) Tm.var) A)
    rw [substComp_id]
    exact h
  have hres := applyMany_aux (I := I) (c := c) (ctor := ctor)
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

end Transport.Mltt.BranchApply
