import Std

/-!
# MLTT core: indexed syntax and typing

This is the syntactic substrate for the transport development.  It is ported
from the `proof-approach` MLTT stage and deliberately differs from
`Scidonia.Cyclic.Syntax.Term` in the Lean examples:

* `ind` carries its parameters and indices;
* `roll` carries all constructor arguments;
* `case` carries a motive `C` that binds the scrutinee, so the result type is
  `subst0 scrut C`, not simply `C`.

The file fixes the syntax, renaming and substitution, signatures, and the
typing judgment over which the transport theorem is stated.
-/

namespace Transport.Mltt

inductive Tm : Type where
  | var : Nat → Tm
  | sort : Nat → Tm
  | pi : Tm → Tm → Tm
  | lam : Tm → Tm → Tm
  | app : Tm → Tm → Tm
  | fix : Tm → Tm → Tm
  | ind : Nat → List Tm → Tm
  | roll : Nat → Nat → List Tm → Tm
  | case : Nat → Nat → Tm → Tm → List Tm → Tm
  deriving Repr

namespace Tm

/-- Look up a branch by constructor index. -/
def branch (brs : List Tm) (c : Nat) : Option Tm :=
  brs[c]?

/-- Structural size, counting every argument and the case motive. -/
def size : Tm → Nat
  | var _ => 1
  | sort _ => 1
  | pi A B => 1 + size A + size B
  | lam A t => 1 + size A + size t
  | app t u => 1 + size t + size u
  | fix A t => 1 + size A + size t
  | ind _ args => 1 + args.foldr (fun u n => size u + n) 0
  | roll _ _ args => 1 + args.foldr (fun u n => size u + n) 0
  | case _ _ scrut C brs =>
      1 + size scrut + size C + brs.foldr (fun u n => size u + n) 0

/-- Rename under a binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => ρ x + 1

/-- Rename under `n` binders. -/
def upRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => upRen (upRenN n ρ)

theorem upRen_id : upRen id = id := by
  funext x
  cases x with
  | zero => rfl
  | succ y => rfl

theorem upRenN_id : ∀ n, upRenN n id = id
  | 0 => rfl
  | n + 1 => by
      show upRen (upRenN n id) = id
      rw [upRenN_id n, upRen_id]

/-- Capture-avoiding renaming.  The `case` motive binds its index variables
and the scrutinee. -/
def rename (ρ : Nat → Nat) : Tm → Tm
  | var x => var (ρ x)
  | sort i => sort i
  | pi A B => pi (rename ρ A) (rename (upRen ρ) B)
  | lam A t => lam (rename ρ A) (rename (upRen ρ) t)
  | app t u => app (rename ρ t) (rename ρ u)
  | fix A t => fix (rename ρ A) (rename (upRen ρ) t)
  | ind I args => ind I (args.map (rename ρ))
  | roll I c args => roll I c (args.map (rename ρ))
  | case I n scrut C brs =>
      case I n (rename ρ scrut) (rename (upRenN (n + 1) ρ) C) (brs.map (rename ρ))

/-- Shift free variables `x ≥ c` by `d`. -/
def shiftSub (d c : Nat) : Nat → Nat :=
  fun x => if x < c then x else x + d

def shift (d c : Nat) (t : Tm) : Tm :=
  rename (shiftSub d c) t

/-- Lift a substitution under a binder. -/
def upSub (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | x + 1 => shift 1 0 (σ x)

/-- Lift a substitution under `n` binders. -/
def upSubN : Nat → (Nat → Tm) → Nat → Tm
  | 0, σ => σ
  | n + 1, σ => upSub (upSubN n σ)

/-- Capture-avoiding substitution.  The `case` motive binds its index
variables and the scrutinee. -/
def subst (σ : Nat → Tm) : Tm → Tm
  | var x => σ x
  | sort i => sort i
  | pi A B => pi (subst σ A) (subst (upSub σ) B)
  | lam A t => lam (subst σ A) (subst (upSub σ) t)
  | app t u => app (subst σ t) (subst σ u)
  | fix A t => fix (subst σ A) (subst (upSub σ) t)
  | ind I args => ind I (args.map (subst σ))
  | roll I c args => roll I c (args.map (subst σ))
  | case I n scrut C brs =>
      case I n (subst σ scrut) (subst (upSubN (n + 1) σ) C) (brs.map (subst σ))

/-- Substitute `u` for de Bruijn variable `0`. -/
def subst0 (u : Tm) (t : Tm) : Tm :=
  subst (fun
    | 0 => u
    | x + 1 => var x) t

end Tm

/-! ## Induction measured by `Tm.size` -/

theorem tm_strong_induction {P : Tm → Prop}
    (step : ∀ t, (∀ s, Tm.size s < Tm.size t → P s) → P t) : ∀ t, P t := by
  intro t
  have key : ∀ n, ∀ t, Tm.size t = n → P t := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro t _
      apply step t
      intro s hs
      exact ih (Tm.size s) (by omega) s rfl
  exact key (Tm.size t) t rfl

theorem size_le_foldr (l : List Tm) (a : Tm) (ha : a ∈ l) :
    Tm.size a ≤ l.foldr (fun u n => Tm.size u + n) 0 := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp
      · have h := ih ha
        simp only [List.foldr_cons]
        omega

/-- Renaming by the identity leaves a term unchanged. -/
theorem rename_id (t : Tm) : Tm.rename id t = t := by
  induction t using tm_strong_induction with
  | step t ih =>
    cases t with
    | var x => simp only [Tm.rename, id]
    | sort i => simp only [Tm.rename]
    | pi A B =>
        simp only [Tm.rename]
        rw [ih A (by simp only [Tm.size]; omega), Tm.upRen_id,
          ih B (by simp only [Tm.size]; omega)]
    | lam A t =>
        simp only [Tm.rename]
        rw [ih A (by simp only [Tm.size]; omega), Tm.upRen_id,
          ih t (by simp only [Tm.size]; omega)]
    | app t u =>
        simp only [Tm.rename]
        rw [ih t (by simp only [Tm.size]; omega),
          ih u (by simp only [Tm.size]; omega)]
    | fix A t =>
        simp only [Tm.rename]
        rw [ih A (by simp only [Tm.size]; omega), Tm.upRen_id,
          ih t (by simp only [Tm.size]; omega)]
    | ind I args =>
        simp only [Tm.rename]
        congr 1
        have hmap : List.map (Tm.rename id) args = List.map id args := by
          apply List.map_congr_left
          intro a ha
          exact ih a (by
            have h := size_le_foldr args a ha
            simp only [Tm.size]
            omega)
        rwa [List.map_id] at hmap
    | roll I c args =>
        simp only [Tm.rename]
        congr 1
        have hmap : List.map (Tm.rename id) args = List.map id args := by
          apply List.map_congr_left
          intro a ha
          exact ih a (by
            have h := size_le_foldr args a ha
            simp only [Tm.size]
            omega)
        rwa [List.map_id] at hmap
    | case I n scrut C brs =>
        simp only [Tm.rename]
        rw [ih scrut (by simp only [Tm.size]; omega), Tm.upRenN_id (n + 1),
          ih C (by simp only [Tm.size]; omega)]
        congr 1
        have hmap : List.map (Tm.rename id) brs = List.map id brs := by
          apply List.map_congr_left
          intro a ha
          exact ih a (by
            have h := size_le_foldr brs a ha
            simp only [Tm.size]
            omega)
        rwa [List.map_id] at hmap

theorem shiftSub_zero (c : Nat) : Tm.shiftSub 0 c = id := by
  funext x
  simp [Tm.shiftSub]

/-- Shifting by zero changes nothing, whatever the threshold. -/
theorem shift_zero_any (c : Nat) (t : Tm) : Tm.shift 0 c t = t := by
  simp only [Tm.shift, shiftSub_zero, rename_id]

/-- Constructor signature: parameter types, result indices, and the index
arguments of each recursive field. -/
structure CtorSig where
  paramTys : List Tm
  recArgs : List (List Tm)
  indices : List Tm
  deriving Repr

/-- Inductive signature: parameters and indices, plus its constructors. -/
structure IndSig where
  params : List Tm
  indices : List Tm
  level : Nat
  ctors : List CtorSig
  deriving Repr

def lookup {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

def lookupInd (env : List IndSig) (I : Nat) : Option IndSig :=
  lookup env I

def lookupCtor (sig : IndSig) (c : Nat) : Option CtorSig :=
  lookup sig.ctors c

/-! ## Strict positivity

The signature shape above is not itself a positivity check.  A family may only
occur recursively through the `recArgs` fields of its constructors.  Occurrences
in the uniform parameters, index types, non-recursive constructor arguments,
result indices, or recursive index arguments are rejected.

`occursIndFuel` is deliberately fuel-bounded.  `occursInd` uses the term's
structural size as fuel, which is an upper bound on the nesting depth of any
occurrence. -/

def occursIndFuel (fuel : Nat) (I : Nat) (t : Tm) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      match t with
      | .var _ => false
      | .sort _ => false
      | .pi A B => occursIndFuel fuel I A || occursIndFuel fuel I B
      | .lam A t => occursIndFuel fuel I A || occursIndFuel fuel I t
      | .app t u => occursIndFuel fuel I t || occursIndFuel fuel I u
      | .fix A t => occursIndFuel fuel I A || occursIndFuel fuel I t
      | .ind J args =>
          (J == I) || args.any (fun a => occursIndFuel fuel I a)
      | .roll _ _ args =>
          args.any (fun a => occursIndFuel fuel I a)
      | .case _ _ scrut C brs =>
          occursIndFuel fuel I scrut
            || occursIndFuel fuel I C
            || brs.any (fun b => occursIndFuel fuel I b)

def occursInd (I : Nat) (t : Tm) : Bool :=
  occursIndFuel (Tm.size t) I t

/-- A family signature is strictly positive in its own index `I` when the
family occurs nowhere except as a direct recursive field described by
`recArgs`. -/
def strictlyPositive (I : Nat) (sig : IndSig) : Bool :=
  (! sig.params.any (occursInd I))
    && (! sig.indices.any (occursInd I))
    && sig.ctors.all (fun ctor =>
        (! ctor.paramTys.any (occursInd I))
          && (! ctor.indices.any (occursInd I))
          && (! ctor.recArgs.any (fun idxs => idxs.any (occursInd I))))

/-- Lookup that refuses a signature which is not strictly positive. -/
def lookupIndStrict (env : List IndSig) (I : Nat) : Option IndSig :=
  match lookupInd env I with
  | some sig => if strictlyPositive I sig then some sig else none
  | none => none

/-- Environment-level invariant: every looked-up family is strictly positive. -/
def wellFormedEnv (env : List IndSig) : Prop :=
  ∀ (I : Nat) (sig : IndSig),
    lookupInd env I = some sig → strictlyPositive I sig = true

/-! ### Signature examples and the gate -/

def natTy : Tm := .ind 0 []
def zeroTm : Tm := .roll 0 0 []
def succTm (n : Tm) : Tm := .roll 0 1 [n]

def Nat_sig : IndSig where
  params := []
  indices := []
  level := 0
  ctors := [
    { paramTys := [], recArgs := [], indices := [] },
    { paramTys := [], recArgs := [[]], indices := [] }
  ]

def Vec_sig : IndSig where
  params := [.sort 0]
  indices := [natTy]
  level := 1
  ctors := [
    { paramTys := [], recArgs := [], indices := [zeroTm] },
    { paramTys := [natTy, .var 0], recArgs := [[.var 1]], indices := [succTm (.var 1)] }
  ]

def Fin_sig : IndSig where
  params := []
  indices := [natTy]
  level := 1
  ctors := [
    { paramTys := [natTy], recArgs := [], indices := [succTm (.var 0)] },
    { paramTys := [natTy], recArgs := [[.var 0]], indices := [succTm (.var 0)] }
  ]

/-- `Eq A x : A → Type`, with `refl A x : Eq A x x`.  The constructor's result
index is `var 1` in full argument order `[A, x]`, i.e. the point `x`. -/
def Eq_sig : IndSig where
  params := [.sort 0, .var 0]
  indices := [.var 1]
  level := 1
  ctors := [
    { paramTys := [], recArgs := [], indices := [.var 1] }
  ]

/-- A negative occurrence: `I` appears to the left of an arrow in a
non-recursive constructor argument. -/
def Bad_sig : IndSig where
  params := []
  indices := []
  level := 0
  ctors := [
    { paramTys := [.pi (.ind 0 []) (.sort 0)], recArgs := [], indices := [] }
  ]

-- Development checks were run separately; the typing stage consumes
-- `lookupIndStrict`, so the gate is not a proof target here.

/-! ## M0b: typing with index-refining case

This is the first typed stage.  The gate is `lookupIndStrict`; `ty_ind`,
`ty_roll`, and `ty_case` are unavailable for a family that is not strictly
positive.

The `case` motive `C` lives under the family indices and the scrutinee.  Each
branch is checked at the `Π`-telescope `branchPi` over the constructor's
argument telescope, and the case result is the motive at the scrutinee and the
scrutinee's index suffix.  For a nullary constructor the telescope is empty and
the branch type is the motive at the constructor's result indices, which the
`Eq`/`J` proofs use.
-/

abbrev Ctx : Type := List Tm
abbrev Env : Type := List IndSig

def ctxExtend (Γ : Ctx) (A : Tm) : Ctx := A :: Γ

def ctxExtendMany (Γ : Ctx) : List Tm → Ctx
  | [] => Γ
  | A :: As =>
      ctxExtendMany (ctxExtend Γ A) (As.map (Tm.shift 1 0))
termination_by As => As.length
decreasing_by
  simp_wf

def ctxLookup : Ctx → Nat → Option Tm
  | [], _ => none
  | A :: _, 0 => some (Tm.shift 1 0 A)
  | _ :: Γ, n + 1 => (ctxLookup Γ n).map (Tm.shift 1 0)

/-- Substitute a list for the first `args.length` variables. -/
def substMany (args : List Tm) (t : Tm) : Tm :=
  Tm.subst (fun x =>
    match args[x]? with
    | some u => u
    | none => Tm.var (x - args.length)) t

/-- Substitute a telescope into a type whose variables are in that telescope's
newest-first de Bruijn order. -/
def substParams (params : List Tm) (t : Tm) : Tm :=
  substMany params.reverse t

/-- Context for a case motive: bind the index types, then bind the scrutinee
at the generic instance over the freshly bound index variables. -/
def caseMotiveCtx (Γ : Ctx) (I : Nat) (sig : IndSig) (params : List Tm) : Ctx :=
  let idxCtx := ctxExtendMany Γ (sig.indices.map (substParams params))
  let n := sig.indices.length
  ctxExtend idxCtx
    (.ind I (params.map (Tm.shift n 0) ++ (List.range n).reverse.map Tm.var))

/-! ## The dependent case branch telescope

The branch of a `case` is a `Π`-telescope over the constructor's argument
telescope `Δ_i = (ctor.paramTys, ctor.recArgs)`, instantiated at the data
parameters, and its value is the matching `λ`-telescope.  The telescope is read
at the depths of its own binders: the entry at position `j` sees the data
parameters shifted to depth `j` and the `j` earlier arguments as binders, and
the tail is read at depth `L = paramTys.length + recArgs.length`.  The branch is
typed in `Γ`, not in an extended branch context, so a renaming of the case term
renames it with the outer renaming.

These definitions live here, before the typing judgment, so the `case` rule can
require a branch at `branchPi`.  The depth-aware commutation lemmas are in
`Transport.Mltt.BranchPiRename` and `Transport.Mltt.BranchPiSubst`.
-/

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

/-- Mapping the identity shift over a list leaves it unchanged. -/
theorem map_shift_zero (xs : List Tm) : xs.map (Tm.shift 0 0) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [shift_zero_any, ih]

/-- For a nullary constructor the `Π`-telescope is empty and the branch type is
the motive instantiated at the `roll` term, the old nullary branch type. -/
theorem branchPi_nullary {I c : Nat} {ctor : CtorSig} {params : List Tm} {C : Tm}
    (hparam : ctor.paramTys = []) (hrec : ctor.recArgs = []) :
    branchPi I c ctor params C =
      substMany
        ([.roll I c params] ++
          (ctor.indices.map (substMany params)).reverse) C := by
  have hraw : branchRawTys I params.length ctor = [] := by
    simp [branchRawTys, hparam, hrec]
  have hmap : params.map (Tm.shift 0 0) = params := map_shift_zero params
  have hbv : branchVars 0 = [] := by simp [branchVars]
  simp only [branchPi, hraw, branchPiAux, branchTy, hparam, hrec,
    List.length_nil, Nat.add_zero, hmap, hbv, List.append_nil]
  rw [shift_zero_any]

/-- The first `n` arguments and the rest. -/
def splitAt (n : Nat) (args : List Tm) : List Tm × List Tm :=
  (args.take n, args.drop n)

def eqTy (A x y : Tm) : Tm := .ind 0 [A, x, y]
def refl (A x : Tm) : Tm := .roll 0 0 [A, x]

/-- Pointwise relation on two lists. -/
def Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

inductive HasType (env : Env) : Ctx → Tm → Tm → Prop
  | var (Γ : Ctx) (x : Nat) (A : Tm) :
      ctxLookup Γ x = some A →
      HasType env Γ (.var x) A
  | sort (Γ : Ctx) (i : Nat) :
      HasType env Γ (.sort i) (.sort (i + 1))
  | pi (Γ : Ctx) (A B : Tm) (i j : Nat) :
      HasType env Γ A (.sort i) →
      HasType env (ctxExtend Γ A) B (.sort j) →
      HasType env Γ (.pi A B) (.sort (Nat.max i j))
  | lam (Γ : Ctx) (A t B : Tm) (i : Nat) :
      HasType env Γ A (.sort i) →
      HasType env (ctxExtend Γ A) t B →
      HasType env Γ (.lam A t) (.pi A B)
  | app (Γ : Ctx) (t u A B : Tm) :
      HasType env Γ t (.pi A B) →
      HasType env Γ u A →
      HasType env Γ (.app t u) (Tm.subst0 u B)
  | ind (Γ : Ctx) (I : Nat) (sig : IndSig) (args : List Tm) :
      lookupIndStrict env I = some sig →
      args.length = sig.params.length + sig.indices.length →
      (∀ (i : Nat) (a A : Tm),
        args[i]? = some a →
        ((sig.params.map (substMany args)) ++
          (sig.indices.map (substParams (args.take sig.params.length))))[i]? = some A →
        HasType env Γ a A) →
      HasType env Γ (.ind I args) (.sort (sig.level + 1))
  | roll (Γ : Ctx) (I : Nat) (sig : IndSig) (c : Nat) (ctor : CtorSig)
      (args : List Tm) :
      lookupIndStrict env I = some sig →
      lookupCtor sig c = some ctor →
      args.length = sig.params.length + ctor.paramTys.length + ctor.recArgs.length →
      (∀ (i : Nat) (a A : Tm),
        (args.take sig.params.length)[i]? = some a →
        (sig.params.map (substMany args))[i]? = some A →
        HasType env Γ a A) →
      (∀ (i : Nat) (a A : Tm),
        ((args.drop sig.params.length).take ctor.paramTys.length)[i]? = some a →
        (ctor.paramTys.map (substMany args))[i]? = some A →
        HasType env Γ a A) →
      (∀ (i : Nat) (r : Tm) (idxs : List Tm),
        ((args.drop sig.params.length).drop ctor.paramTys.length)[i]? = some r →
        ctor.recArgs[i]? = some idxs →
        HasType env Γ r (.ind I (args.take sig.params.length ++ idxs.map (substMany args)))) →
      HasType env Γ (.roll I c args)
        (.ind I (args.take sig.params.length ++
          ctor.indices.map (substMany args)))
  | case (Γ : Ctx) (I : Nat) (n : Nat) (sig : IndSig) (scrut C : Tm) (brs : List Tm) (i : Nat)
      (args : List Tm) :
      lookupIndStrict env I = some sig →
      n = sig.indices.length →
      args.length = sig.params.length + sig.indices.length →
      HasType env Γ scrut (.ind I args) →
      HasType env
        (caseMotiveCtx Γ I sig (args.take sig.params.length))
        C (.sort i) →
      brs.length = sig.ctors.length →
      (∀ (c : Nat) (ctor : CtorSig) (br : Tm),
        lookupCtor sig c = some ctor →
        Tm.branch brs c = some br →
        HasType env Γ br
          (branchPi I c ctor (args.take sig.params.length) C)) →
      HasType env Γ (.case I n scrut C brs)
        (substMany ([scrut] ++ (args.drop sig.params.length).reverse) C)

/-! ### The Eq/J eliminator

`J A x P d y p = case p of refl => d`, with motive `P y p`.
-/

def ctxJ : Ctx := [
  eqTy (.var 4) (.var 3) (.var 0),
  .var 3,
  .app (.app (.var 0) (.var 1)) (refl (.var 2) (.var 1)),
  .pi (.var 1) (.pi (eqTy (.var 2) (.var 1) (.var 0)) (.sort 0)),
  .var 0,
  .sort 0
]

def jMotive : Tm :=
  .app (.app (.var 5) (.var 1)) (.var 0)

def jTerm : Tm :=
  .case 0 1 (.var 0) jMotive [.var 2]

def jResult : Tm :=
  .app (.app (.var 3) (.var 1)) (.var 0)

def J_has_type : Prop :=
  HasType [Eq_sig] ctxJ jTerm jResult

end Transport.Mltt
