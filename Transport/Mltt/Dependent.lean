import Transport.Mltt.Core

/-!
# Dependent elimination for indexed families

The core `HasType.case` types each branch at the Π-telescope
`branchPi I c ctor params C` over the constructor's argument telescope, read at
the depths of its own binders.  This file adds a separate dependent judgment
`HasTypeDep` with the same dependent `case` rule, so the existing Eq weakening
and beta proofs keep their current induction.

The branch is a Π-telescope over the constructor's argument telescope
`Δ_i = (ctor.paramTys, ctor.recArgs)`, instantiated at the data parameters,
and the branch value is the matching λ-telescope.  The telescope definitions
(`branchPi`, `branchTys`, `branchTy`, `branchLam`) live in
`Transport.Mltt.Core`, before both judgments, so the two case rules can share
them.  The branch result is the motive at the constructor's result indices and
the `roll` term, the non-recursive case branch `Π Δ_i. P u_i (c_i Δ_i)`.

The relation's core is its own: `var`, `sort`, `pi`, `lam`, `app`, and `ind`
carry `HasTypeDep` premises, and `rollDep` and `caseDep` add the dependent
eliminators.  A derivation therefore never passes through the old judgment.
Renaming is proved in `Transport.Mltt.HasTypeDepRename`, under the
telescope-ordering invariant `EnvBranchOrdered` that the depth-aware reading
needs.  Substitution is in `Transport.Mltt.HasTypeDepSubst`, over a dependent
context morphism: the old `CtxMap` types a substituted variable by `HasType`,
which is not a `HasTypeDep` derivation.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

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
