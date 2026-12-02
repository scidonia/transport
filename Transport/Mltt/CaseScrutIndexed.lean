import Transport.Mltt.HasTypeDepConv

set_option linter.deprecated false

/-!
# Typing a case whose scrutinee changes family indices

A `case` typing is a dependent elimination whose result type instantiates the
motive at the scrutinee and the family indices.  When a contextual step
rewrites the scrutinee to a term typed at a different instance of the same
family, an explicit typed index conversion supplies the transport.

This file types that reduct at the source elimination's result type, not at
the instance of the rewritten scrutinee.  The same-instance statement lives in
`Transport.Mltt.CaseScrutTyped`.  No iota or `J` soundness is claimed.
-/

namespace Transport.Mltt.Dependent

theorem caseScrutIndexed_hasTypeConv
    {env : Env} {Γ : Ctx} {I n : Nat} {sig : IndSig} {s s' C : Tm}
    {brs : List Tm} {i : Nat} {args args' : List Tm} {k : Nat}
    (hlook : lookupIndStrict env I = some sig)
    (hn : n = sig.indices.length)
    (hlen : args.length = sig.params.length + sig.indices.length)
    (hmotive : HasType env
      (caseMotiveCtx Γ I sig (args.take sig.params.length)) C (.sort i))
    (hbrs : brs.length = sig.ctors.length)
    (hbranch : ∀ (c : Nat) (ctor : CtorSig) (br : Tm),
      lookupCtor sig c = some ctor →
      Tm.branch brs c = some br →
      HasType env Γ br
        (branchPi I c ctor (args.take sig.params.length) C))
    (hs' : HasType env Γ s' (.ind I args'))
    (hindex : TypedConv env Γ k (.ind I args') (.ind I args))
    (hstep : StepDepCtx env s s') :
    HasTypeDepConv env Γ (.case I n s' C brs)
      (substMany ([s] ++ (args.drop sig.params.length).reverse) C) := by
  refine HasTypeDepConv.conv
    (HasTypeDepConv.case Γ I n sig s' C brs i args hlook hn hlen
      (.conv (.ofHasType hs') hindex.toConv)
      (.ofHasType hmotive)
      hbrs
      (fun c ctor br hctor hbr => .ofHasType (hbranch c ctor br hctor hbr)))
    ?_
  exact substMany_cons_conv hstep.toConv

def Idx2_sig : IndSig where
  params := []
  indices := [.sort 1, .sort 1]
  level := 0
  ctors := [
    { paramTys := [], recArgs := [], indices := [.sort 1, .sort 1] }
  ]

def idx2Args' : List Tm :=
  [.app (.lam (.sort 1) (.sort 0)) (.sort 0), .sort 0]

def idx2Args : List Tm := [.sort 0, .sort 0]

theorem caseScrutIndexed_witness :
    idx2Args' ≠ idx2Args ∧
    HasTypeDepConv [Idx2_sig] [.ind 0 idx2Args']
      (.case 0 2 (.var 0) (.sort 1) [.sort 0]) (.sort 1) := by
  constructor
  · intro h
    have h1 : Tm.app (.lam (.sort 1) (.sort 0)) (.sort 0) = Tm.sort 0 := by
      simpa [idx2Args', idx2Args] using
        congrArg (fun xs : List Tm => xs.headD (.var 0)) h
    cases h1
  · have hpos : strictlyPositive 0 Idx2_sig = true := by
      simp [strictlyPositive, occursInd, Tm.size, Idx2_sig]
    have hlook : lookupIndStrict [Idx2_sig] 0 = some Idx2_sig := by
      simp [lookupIndStrict, lookupInd, lookup, hpos]
    have hs' : HasType [Idx2_sig] [.ind 0 idx2Args'] (.var 0) (.ind 0 idx2Args') := by
      refine HasType.var _ 0 _ ?_
      simp [ctxLookup, Tm.shift, Tm.rename, idx2Args']
    have hmotive : HasType [Idx2_sig]
        (caseMotiveCtx [.ind 0 idx2Args'] 0 Idx2_sig (idx2Args.take Idx2_sig.params.length))
        (.sort 1) (.sort 2) :=
      HasType.sort _ 1
    have hredex : HasType [Idx2_sig] [.ind 0 idx2Args']
        (.app (.lam (.sort 1) (.sort 0)) (.sort 0)) (.sort 1) := by
      have hlam : HasType [Idx2_sig] [.ind 0 idx2Args']
          (.lam (.sort 1) (.sort 0)) (.pi (.sort 1) (.sort 1)) :=
        HasType.lam _ (.sort 1) (.sort 0) (.sort 1) 2
          (HasType.sort _ 1) (HasType.sort _ 0)
      simpa [Tm.subst0, Tm.subst] using
        (HasType.app [.ind 0 idx2Args'] (.lam (.sort 1) (.sort 0)) (.sort 0)
          (.sort 1) (.sort 1) hlam (HasType.sort _ 0))
    have hIdxTypes' : (Idx2_sig.indices.map
        (substParams (idx2Args'.take Idx2_sig.params.length))) = [.sort 1, .sort 1] := by
      simp [Idx2_sig, substParams, substMany, Tm.subst]
    have hArgs' : HasType [Idx2_sig] [.ind 0 idx2Args']
        (.ind 0 idx2Args') (.sort 1) := by
      refine HasType.ind [.ind 0 idx2Args'] 0 Idx2_sig idx2Args' hlook ?_ ?_
      · simp [Idx2_sig, idx2Args']
      · intro i a A ha hA
        rw [show (Idx2_sig.params.map (substMany idx2Args')) ++
            (Idx2_sig.indices.map
              (substParams (idx2Args'.take Idx2_sig.params.length))) =
              [.sort 1, .sort 1] by
          simpa [Idx2_sig] using hIdxTypes'] at hA
        cases i with
        | zero =>
            simp only [idx2Args', List.getElem?_cons_zero,
              Option.some.injEq] at ha hA
            rw [← ha, ← hA]
            exact hredex
        | succ i =>
            cases i with
            | zero =>
                simp only [idx2Args', List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.some.injEq] at ha hA
                rw [← ha, ← hA]
                exact HasType.sort _ 0
            | succ i => cases ha
    have hIdxTypes : (Idx2_sig.indices.map
        (substParams (idx2Args.take Idx2_sig.params.length))) = [.sort 1, .sort 1] := by
      simp [Idx2_sig, idx2Args, substParams, substMany, Tm.subst]
    have hArgs : HasType [Idx2_sig] [.ind 0 idx2Args']
        (.ind 0 idx2Args) (.sort 1) := by
      refine HasType.ind [.ind 0 idx2Args'] 0 Idx2_sig idx2Args hlook ?_ ?_
      · simp [Idx2_sig, idx2Args]
      · intro i a A ha hA
        rw [show (Idx2_sig.params.map (substMany idx2Args)) ++
            (Idx2_sig.indices.map
              (substParams (idx2Args.take Idx2_sig.params.length))) =
              [.sort 1, .sort 1] by
          simpa [Idx2_sig] using hIdxTypes'] at hA
        cases i with
        | zero =>
            simp only [idx2Args, List.getElem?_cons_zero,
              Option.some.injEq] at ha hA
            rw [← ha, ← hA]
            exact HasType.sort _ 0
        | succ i =>
            cases i with
            | zero =>
                simp only [idx2Args, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.some.injEq] at ha hA
                rw [← ha, ← hA]
                exact HasType.sort _ 0
            | succ i => cases ha
    have hconv : StepDepConv [Idx2_sig] (.ind 0 idx2Args') (.ind 0 idx2Args) :=
      StepDepConv.ind (StepDepConvList.cons
        (by simpa [Tm.subst0, Tm.subst] using
          (StepDepConv.ofStep (StepDep.beta (.sort 1) (.sort 0) (.sort 0))))
        (StepDepConvList.cons (StepDepConv.refl (.sort 0)) StepDepConvList.nil))
    have hindex : TypedConv [Idx2_sig] [.ind 0 idx2Args'] 1
        (.ind 0 idx2Args') (.ind 0 idx2Args) :=
      ⟨hArgs', hArgs, hconv⟩
    have hstep : StepDepCtx [Idx2_sig]
        (.app (.lam (.sort 0) (.var 0)) (.var 0)) (.var 0) := by
      simpa [Tm.subst0, Tm.subst] using
        (StepDepCtx.ofStep (StepDep.beta (.sort 0) (.var 0) (.var 0)))
    have hbranch : ∀ (c : Nat) (ctor : CtorSig) (br : Tm),
        lookupCtor Idx2_sig c = some ctor →
        Tm.branch [.sort 0] c = some br →
        HasType [Idx2_sig] [.ind 0 idx2Args'] br
          (branchPi 0 c ctor (idx2Args.take Idx2_sig.params.length) (.sort 1)) := by
      intro c ctor br hctor hbr
      have hctor' : ctor =
          { paramTys := [], recArgs := [], indices := [.sort 1, .sort 1] } := by
        cases c with
        | zero =>
            rw [show lookupCtor Idx2_sig 0 = some
                { paramTys := [], recArgs := [], indices := [.sort 1, .sort 1] } by
              simp [Idx2_sig, lookupCtor, lookup]] at hctor
            exact (Option.some.inj hctor).symm
        | succ c => simp [Idx2_sig, lookupCtor, lookup] at hctor
      have hbr' : br = .sort 0 := by
        cases c with
        | zero =>
            rw [show Tm.branch [.sort 0] 0 = some (.sort 0) by simp [Tm.branch]] at hbr
            exact (Option.some.inj hbr).symm
        | succ c => simp [Idx2_sig, lookupCtor, lookup] at hctor
      subst hctor'
      subst hbr'
      simpa [branchPi, branchPiAux, branchRawTys, branchTy, branchVars,
        branchEntry, branchDepthSub, substMany, Tm.subst, Tm.shift, Tm.rename,
        Tm.shiftSub, List.take, Idx2_sig] using
        (HasType.sort (env := [Idx2_sig]) (Γ := [.ind 0 idx2Args']) 0)
    simpa [Idx2_sig, idx2Args, substMany, Tm.subst] using
      (caseScrutIndexed_hasTypeConv
        (env := [Idx2_sig]) (Γ := [.ind 0 idx2Args'])
        (I := 0) (n := 2) (sig := Idx2_sig)
        (s := .app (.lam (.sort 0) (.var 0)) (.var 0)) (s' := .var 0)
        (C := .sort 1) (brs := [.sort 0]) (i := 2) (args := idx2Args)
        (args' := idx2Args') (k := 1)
        hlook (by simp [Idx2_sig]) (by simp [Idx2_sig, idx2Args])
        hmotive (by simp [Idx2_sig]) hbranch hs' hindex hstep)

end Transport.Mltt.Dependent
