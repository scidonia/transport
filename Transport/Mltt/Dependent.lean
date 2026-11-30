import Transport.Mltt.Core

/-!
# Dependent elimination for indexed families

The core `HasType.case` only eliminates nullary constructors: it requires
`ctor.paramTys = []` and `ctor.recArgs = []`.  This file adds the dependent
case rule for an arbitrary constructor telescope.

The branch is a Π-telescope over the constructor's argument telescope
`Δ_i = (ctor.paramTys, ctor.recArgs)`, instantiated at the data parameters,
and the branch value is the matching λ-telescope.  The telescope is read at
the depths of its own binders: the entry at position `j` sees the data
parameters shifted to depth `j` and the `j` earlier arguments as binders, and
the tail is read at depth `L = paramTys.length + recArgs.length`.  The branch
is typed in `Γ`, not in an extended branch context, so a renaming of the case
term renames it with the outer renaming.  The branch result is the motive at
the constructor's result indices and the `roll` term, the non-recursive case
branch `Π Δ_i. P u_i (c_i Δ_i)`.

The relation is separate from `HasType` so the existing Eq weakening and beta
proofs keep their current induction.  Its core is its own: `var`, `sort`,
`pi`, `lam`, `app`, and `ind` carry `HasTypeDep` premises, and `rollDep` and
`caseDep` add the dependent eliminators.  A derivation therefore never passes
through the old judgment.  Renaming is proved in
`Transport.Mltt.HasTypeDepRename`, under the telescope-ordering invariant
`EnvBranchOrdered` that the depth-aware reading needs.  Substitution is in
`Transport.Mltt.HasTypeDepSubst`, over a dependent context morphism: the old
`CtxMap` types a substituted variable by `HasType`, which is not a
`HasTypeDep` derivation.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-- The constructor arguments as branch variables, in binding order. -/
def branchVars (n : Nat) : List Tm := (List.range n).reverse.map Tm.var

/-- The constructor arguments as a raw telescope: the data parameters are the
variables `0 … P-1`, and a recursive field contributes the family applied to
those parameters and its own recursive index arguments.  This is the depth-0
image of the constructor argument types; `branchTys` reads each entry at the
depth of its own binder. -/
def branchRawTys (I P : Nat) (ctor : CtorSig) : List Tm :=
  ctor.paramTys ++
    ctor.recArgs.map (fun idxs =>
      .ind I (List.map Tm.var (List.range P) ++ idxs))

/-- The substitution that reads a raw constructor-argument type at telescope
depth `j`: the data parameters moved to depth `j`, and the `j` earlier
arguments as their binders. -/
def branchDepthSub (params : List Tm) (j : Nat) : List Tm :=
  params.map (Tm.shift j 0) ++ branchVars j

/-- A raw constructor-argument type read at telescope depth `j`. -/
def branchEntry (params : List Tm) (j : Nat) (T : Tm) : Tm :=
  substMany (branchDepthSub params j) T

/-- The raw telescope read at the depths of its binders. -/
def branchTysAux (params : List Tm) : Nat → List Tm → List Tm
  | _, [] => []
  | j, T :: Ts => branchEntry params j T :: branchTysAux params (j + 1) Ts

/-- The constructor argument types of the branch telescope, in binding order.
The entry at position `j` is read at depth `j`, so it mentions the data
parameters and only the `j` earlier constructor arguments. -/
def branchTys (I : Nat) (ctor : CtorSig) (params : List Tm) : List Tm :=
  branchTysAux params 0 (branchRawTys I params.length ctor)

/-- The branch result type, read at telescope depth
`L = ctor.paramTys.length + ctor.recArgs.length`: the motive at the
constructor's result indices and at the `roll` term.  The motive's context
variables are moved to the telescope depth by `Tm.shift L (n + 1)`, where `n`
is the constructor's result-index count. -/
def branchTy (I c : Nat) (ctor : CtorSig) (params : List Tm) (C : Tm) : Tm :=
  let L := ctor.paramTys.length + ctor.recArgs.length
  let ys := params.map (Tm.shift L 0) ++ branchVars L
  substMany
    ([.roll I c ys] ++ (ctor.indices.map (substMany ys)).reverse)
    (Tm.shift L (ctor.indices.length + 1) C)

/-- The branch type as a Π-telescope over the constructor arguments, with the
entries read at their binder depths.  The first raw entry is the outermost
binder, so the last entry — the type of the argument that `branchTy` names
`var 0`, see `branchVars` — is the innermost binder. -/
def branchPiAux (I c : Nat) (ctor : CtorSig) (params : List Tm) :
    Nat → List Tm → Tm → Tm
  | _, [], C => branchTy I c ctor params C
  | j, T :: Ts, C =>
      .pi (branchEntry params j T) (branchPiAux I c ctor params (j + 1) Ts C)

/-- The branch type as a Π-telescope over the constructor arguments. -/
def branchPi (I c : Nat) (ctor : CtorSig) (params : List Tm) (C : Tm) : Tm :=
  branchPiAux I c ctor params 0 (branchRawTys I params.length ctor) C

/-- The branch value as a λ-telescope over the constructor arguments, with the
same binder types and order as `branchPi`. -/
def branchLamAux (params : List Tm) : Nat → List Tm → Tm → Tm
  | _, [], br => br
  | j, T :: Ts, br =>
      .lam (branchEntry params j T) (branchLamAux params (j + 1) Ts br)

/-- The branch value as a λ-telescope over the constructor arguments. -/
def branchLam (I : Nat) (ctor : CtorSig) (params : List Tm) (br : Tm) : Tm :=
  branchLamAux params 0 (branchRawTys I params.length ctor) br

/-- Typing with dependent elimination. -/
inductive HasTypeDep (env : Env) : Ctx → Tm → Tm → Prop
  | var (Γ : Ctx) (x : Nat) (A : Tm) :
      ctxLookup Γ x = some A →
      HasTypeDep env Γ (.var x) A
  | sort (Γ : Ctx) (i : Nat) :
      HasTypeDep env Γ (.sort i) (.sort (i + 1))
  | pi (Γ : Ctx) (A B : Tm) (i j : Nat) :
      HasTypeDep env Γ A (.sort i) →
      HasTypeDep env (ctxExtend Γ A) B (.sort j) →
      HasTypeDep env Γ (.pi A B) (.sort (Nat.max i j))
  | lam (Γ : Ctx) (A t B : Tm) (i : Nat) :
      HasTypeDep env Γ A (.sort i) →
      HasTypeDep env (ctxExtend Γ A) t B →
      HasTypeDep env Γ (.lam A t) (.pi A B)
  | app (Γ : Ctx) (t u A B : Tm) :
      HasTypeDep env Γ t (.pi A B) →
      HasTypeDep env Γ u A →
      HasTypeDep env Γ (.app t u) (Tm.subst0 u B)
  | ind (Γ : Ctx) (I : Nat) (sig : IndSig) (args : List Tm) :
      lookupIndStrict env I = some sig →
      args.length = sig.params.length + sig.indices.length →
      (∀ (i : Nat) (a A : Tm),
        args[i]? = some a →
        ((sig.params.map (substMany args)) ++
          (sig.indices.map (substParams (args.take sig.params.length))))[i]? = some A →
        HasTypeDep env Γ a A) →
      HasTypeDep env Γ (.ind I args) (.sort (sig.level + 1))
  | rollDep (Γ : Ctx) (I : Nat) (sig : IndSig) (c : Nat) (ctor : CtorSig)
      (args : List Tm) :
      lookupIndStrict env I = some sig →
      lookupCtor sig c = some ctor →
      args.length = sig.params.length + ctor.paramTys.length + ctor.recArgs.length →
      (∀ (i : Nat) (a A : Tm),
        (args.take sig.params.length)[i]? = some a →
        (sig.params.map (substMany args))[i]? = some A →
        HasTypeDep env Γ a A) →
      (∀ (i : Nat) (a A : Tm),
        ((args.drop sig.params.length).take ctor.paramTys.length)[i]? = some a →
        (ctor.paramTys.map (substMany args))[i]? = some A →
        HasTypeDep env Γ a A) →
      (∀ (i : Nat) (r : Tm) (idxs : List Tm),
        ((args.drop sig.params.length).drop ctor.paramTys.length)[i]? = some r →
        ctor.recArgs[i]? = some idxs →
        HasTypeDep env Γ r
          (.ind I (args.take sig.params.length ++ idxs.map (substMany args)))) →
      HasTypeDep env Γ (.roll I c args)
        (.ind I (args.take sig.params.length ++ ctor.indices.map (substMany args)))
  | caseDep (Γ : Ctx) (I n : Nat) (sig : IndSig) (scrut C : Tm) (brs : List Tm)
      (i : Nat) (args : List Tm) :
      lookupIndStrict env I = some sig →
      n = sig.indices.length →
      args.length = sig.params.length + sig.indices.length →
      HasTypeDep env Γ scrut (.ind I args) →
      HasTypeDep env
        (caseMotiveCtx Γ I sig (args.take sig.params.length))
        C (.sort i) →
      brs.length = sig.ctors.length →
      (∀ (c : Nat) (ctor : CtorSig) (br : Tm),
        lookupCtor sig c = some ctor →
        Tm.branch brs c = some br →
        HasTypeDep env Γ br
          (branchPi I c ctor (args.take sig.params.length) C)) →
      HasTypeDep env Γ (.case I n scrut C brs)
        (substMany ([scrut] ++ (args.drop sig.params.length).reverse) C)


/-! ## A dependent case with a constructor parameter

`Unit_sig` has one constructor `c (A : sort 1) : Unit`.  The case below
eliminates it at the constant motive `sort 1`; the branch is
`λ (A : sort 1). sort 0`, a telescope abstraction over the constructor
argument, typed at `Π (A : sort 1). sort 1`.
-/

def Unit_sig : IndSig where
  params := []
  indices := []
  level := 0
  ctors := [
    { paramTys := [.sort 1], recArgs := [], indices := [] }
  ]

def unitVal : Tm := .roll 0 0 [.sort 0]

/-- `unitVal` under the dependent `roll` rule. -/
theorem unitVal_hasTypeDep : HasTypeDep [Unit_sig] [] unitVal (.ind 0 []) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, occursIndFuel, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  refine HasTypeDep.rollDep [] 0 Unit_sig 0 (Unit_sig.ctors[0]) [.sort 0]
    hlook ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · intro i a A ha _
    simp [Unit_sig] at ha
  · intro i a A ha hA
    cases i with
    | zero =>
        simp [Unit_sig, substMany, Tm.subst] at ha hA
        subst a
        subst A
        exact HasTypeDep.sort [] 0
    | succ i =>
        simp [Unit_sig] at ha
  · intro i r idxs _ hidx
    simp [Unit_sig] at hidx

theorem unit_caseDep :
    HasTypeDep [Unit_sig] []
      (.case 0 0 unitVal (.sort 1)
        [branchLam 0 (Unit_sig.ctors[0]) [] (.sort 0)]) (.sort 1) := by
  have hpos : strictlyPositive 0 Unit_sig = true := by
    simp [strictlyPositive, occursInd, occursIndFuel, Tm.size, Unit_sig]
  have hlook : lookupIndStrict [Unit_sig] 0 = some Unit_sig := by
    simp [lookupIndStrict, lookupInd, lookup, hpos]
  simpa [substMany, Tm.subst, Unit_sig] using
    (HasTypeDep.caseDep [] 0 0 Unit_sig unitVal (.sort 1)
      [branchLam 0 (Unit_sig.ctors[0]) [] (.sort 0)] 2 []
      hlook rfl rfl
      unitVal_hasTypeDep
      (HasTypeDep.sort (env := [Unit_sig])
        (caseMotiveCtx [] 0 Unit_sig
          (List.take Unit_sig.params.length ([] : List Tm))) 1)
      rfl
      (by
        intro c ctor br hctor hbr
        cases c with
        | zero =>
            simp [Unit_sig, lookupCtor, lookup] at hctor
            subst hctor
            simp [Tm.branch] at hbr
            subst hbr
            simpa [branchLam, branchLamAux, branchPi, branchPiAux, branchRawTys,
              branchTys, branchTysAux, branchTy, branchVars, branchEntry,
              branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
              Tm.shiftSub, Unit_sig]
              using (HasTypeDep.lam (env := [Unit_sig]) [] (.sort 1) (.sort 0) (.sort 1) 2
                (HasTypeDep.sort [] 1)
                (HasTypeDep.sort [.sort 1] 0))
        | succ c =>
            simp [Unit_sig, lookupCtor, lookup] at hctor))

end Transport.Mltt.Dependent
