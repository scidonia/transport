import Transport.Mltt.StepConv
import Transport.Mltt.Weaken
import Transport.Mltt.ScopedSubst

/-!
# The nullary `case`/`roll` iota step

A `case` whose scrutinee is a `roll` reduces to the branch selected by the
constructor index.  The typing rule for `case` checks each branch at the
constructor's *result indices*, substituted by the scrutinee's full index
list, while the case result substitutes the index suffix of that list.  A
constructor result index is scoped by the family parameters, so the two
substitutions agree on it; the theorem carries `WellFormedSig` for that
scoping fact.

`caseIota_preserves_hasType` proves this for the nullary case.  The
computation rule itself is `StepConv.caseIota`.
-/

namespace Transport.Mltt

open Transport.Mltt.Subst
open Transport.Mltt.Scoped

theorem caseIota_preserves_hasType {env : Env} {Γ : Ctx} {I n c : Nat}
    {sig : IndSig} {ctor : CtorSig} {args brs : List Tm} {C br A : Tm}
    (hsig : lookupIndStrict env I = some sig)
    (hctor : lookupCtor sig c = some ctor)
    (hwf : WellFormedSig sig)
    (hparam : ctor.paramTys = []) (hrec : ctor.recArgs = [])
    (hbr : Tm.branch brs c = some br)
    (h : HasType env Γ (.case I n (.roll I c args) C brs) A) :
    HasType env Γ br A := by
  -- Invert the `case` rule; the hypothesis `hc` fixes the family signature,
  -- the scrutinee, and the case's index arguments.
  cases h with
  | case Γc Ic nc sigc scrutc Cc brsc ic argsc hsigc _hnc _hlenc hscrutc _hmotivec
      _hbrlenc hbrc =>
    -- The scrutinee is a `roll`, so its type exposes the constructor's
    -- result indices.
    cases hscrutc with
    | roll Γr Ir sigr cr ctorr argsr hsigr hctorr hlenr _hparamsr _hctysr _hrecr =>
      have hsigeqc : sigc = sig := by
        rw [hsig] at hsigc
        exact (Option.some.inj hsigc).symm
      have hsigeqr : sigr = sig := by
        rw [hsig] at hsigr
        exact (Option.some.inj hsigr).symm
      subst sigc
      subst sigr
      have hctoreqr : ctorr = ctor := by
        rw [hctor] at hctorr
        exact (Option.some.inj hctorr).symm
      subst ctorr
      -- A nullary constructor takes exactly the family parameters.
      have harglen : args.length = sig.params.length := by
        simpa [hparam, hrec] using hlenr
      have hbranch := hbrc c ctor br hctor hbr hparam hrec
      -- The branch substitutes the scrutinee's index list, which extends the
      -- constructor's parameter list by its result indices.  A constructor
      -- result index mentions only the parameters, so the extra entries do not
      -- change its substitution.
      have hmem : ctor ∈ sig.ctors := by
        unfold lookupCtor lookup at hctor
        cases hc : sig.ctors[c]? with
        | none => simp [hc] at hctor
        | some x =>
            simp [hc] at hctor
            subst hctor
            exact List.mem_iff_getElem?.mpr ⟨c, hc⟩
      have hsubeq :
          List.map (substMany (args ++ List.map (substMany args) ctor.indices))
              ctor.indices
            = List.map (substMany args) ctor.indices := by
        apply List.map_congr_left
        intro d hd
        apply substMany_append_of_wellScoped
        have hsc : WellScoped args.length d := by
          rw [harglen]
          exact (hwf.2.2 ctor hmem).2.1 d hd
        exact hsc
      rw [← harglen] at hbranch ⊢
      simp only [List.take_length, List.take_left, List.drop_left] at hbranch ⊢
      rw [hsubeq] at hbranch
      exact hbranch

/-! ## A non-vacuity witness

The Eq constructor `refl` is nullary.  In the context
`[var 0 : var 1, var 1 : sort 0]`, the instance `refl (var 1) (var 0)` has type
`Eq (var 1) (var 0) (var 0)`, and eliminating it at the constant motive
`sort 0` with branch `var 1` has the same type as that branch. -/

/-- The context displays `var 0 : var 1` and `var 1 : sort 0`. -/
private def eqCtx : Ctx := [.var 0, .sort 0]

/-- The `refl` instance's parameters: a small type and its inhabitant. -/
private def eqIotaArgs : List Tm := [.var 1, .var 0]

/-- The single branch, whose term is the inhabitant `var 1`. -/
private def eqIotaBrs : List Tm := [.var 1]

private theorem eqIotaCtx_zero : ctxLookup eqCtx 0 = some (.var 1) := by
  simp [eqCtx, ctxLookup, Tm.shift, Tm.rename, Tm.shiftSub]

private theorem eqIotaCtx_one : ctxLookup eqCtx 1 = some (.sort 0) := by
  simp [eqCtx, ctxLookup, Tm.shift, Tm.rename]

private theorem lookupIndStrict_Eq_sig_zero :
    lookupIndStrict [Eq_sig] 0 = some Eq_sig := by
  simp [lookupIndStrict, lookupInd, lookup, Eq_sig, strictlyPositive, occursInd,
    occursIndFuel, Tm.size, List.any, List.all]

private theorem lookupCtor_Eq_sig_zero :
    lookupCtor Eq_sig 0 = some Transport.Mltt.Weaken.eqCtor := by
  simp [lookupCtor, lookup, Eq_sig, Transport.Mltt.Weaken.eqCtor]

private theorem lookupCtor_Eq_sig_succ (k : Nat) :
    lookupCtor Eq_sig (k + 1) = none := by
  simp [lookupCtor, lookup, Eq_sig]

/-- `refl (var 1) (var 0)` is typed at the `Eq` instance whose two indices
are both `var 0`. -/
private theorem eqIotaRoll_hasType :
    HasType [Eq_sig] eqCtx (.roll 0 0 eqIotaArgs)
      (.ind 0 [.var 1, .var 0, .var 0]) := by
  suffices hraw : HasType [Eq_sig] eqCtx (.roll 0 0 eqIotaArgs)
      (Tm.ind 0
        (List.take Eq_sig.params.length eqIotaArgs ++
          List.map (substMany eqIotaArgs)
            Transport.Mltt.Weaken.eqCtor.indices)) by
    simpa only [eqIotaArgs, Eq_sig, Transport.Mltt.Weaken.eqCtor,
      substMany, Tm.subst, List.length, List.take, List.map, List.reverse, List.reverseAux, List.getElem?_cons_zero, List.getElem?_cons_succ, List.append,
      List.nil_append, List.cons_append] using hraw
  refine HasType.roll eqCtx 0 Eq_sig 0 Transport.Mltt.Weaken.eqCtor eqIotaArgs
    lookupIndStrict_Eq_sig_zero lookupCtor_Eq_sig_zero ?_ ?_ ?_ ?_
  · simp [eqIotaArgs, Eq_sig, Transport.Mltt.Weaken.eqCtor]
  · intro i a A ha hA
    cases i with
    | zero =>
        simp [eqIotaArgs, Eq_sig, substMany, Tm.subst, List.take, List.map] at ha hA
        cases ha
        cases hA
        exact HasType.var eqCtx 1 (.sort 0) eqIotaCtx_one
    | succ i =>
        cases i with
        | zero =>
            simp [eqIotaArgs, Eq_sig, substMany, Tm.subst, List.take, List.map] at ha hA
            cases ha
            cases hA
            exact HasType.var eqCtx 0 (.var 1) eqIotaCtx_zero
        | succ i => simp [eqIotaArgs, Eq_sig, List.take] at ha
  · intro i a A ha _
    simp [Transport.Mltt.Weaken.eqCtor] at ha
  · intro i r idxs _ hidx
    simp [Transport.Mltt.Weaken.eqCtor] at hidx

/-- Eliminating `refl (var 1) (var 0)` at the constant motive `sort 0`. -/
private theorem eqIotaCase_hasType :
    HasType [Eq_sig] eqCtx
      (.case 0 1 (.roll 0 0 eqIotaArgs) (.sort 0) eqIotaBrs) (.sort 0) := by
  suffices hraw : HasType [Eq_sig] eqCtx
      (.case 0 1 (.roll 0 0 eqIotaArgs) (.sort 0) eqIotaBrs)
      (substMany ([.roll 0 0 eqIotaArgs] ++
        (List.drop Eq_sig.params.length [.var 1, .var 0, .var 0]).reverse)
        (.sort 0)) by
    simpa only [substMany, Tm.subst] using hraw
  refine HasType.case (Γ := eqCtx) (I := 0) (n := 1) (sig := Eq_sig)
    (scrut := .roll 0 0 eqIotaArgs) (C := .sort 0) (brs := eqIotaBrs)
    (i := 1) (args := [.var 1, .var 0, .var 0])
    lookupIndStrict_Eq_sig_zero (by simp [Eq_sig]) ?_
    eqIotaRoll_hasType ?_ (by simp [eqIotaBrs, Eq_sig]) ?_
  · simp [Eq_sig]
  · exact HasType.sort _ 0
  · intro c ctor br hc hb hp hr
    cases c with
    | zero =>
        rw [lookupCtor_Eq_sig_zero] at hc
        injection hc with hceq
        subst ctor
        simp [eqIotaBrs, Tm.branch] at hb
        subst br
        simpa [substMany, Tm.subst] using
          (HasType.var eqCtx 1 (.sort 0) eqIotaCtx_one)
    | succ k =>
        rw [lookupCtor_Eq_sig_succ k] at hc
        cases hc

/-- The iota step is not vacuous: the well-typed `case` above reduces to the
branch `var 1`, and the branch is typed at the case's own type. -/
theorem caseIota_witness :
    HasType [Eq_sig] eqCtx
        (.case 0 1 (.roll 0 0 eqIotaArgs) (.sort 0) eqIotaBrs) (.sort 0) ∧
      HasType [Eq_sig] eqCtx (.var 1) (.sort 0) := by
  have hbr : Tm.branch eqIotaBrs 0 = some (.var 1) := by
    simp [eqIotaBrs, Tm.branch]
  exact ⟨eqIotaCase_hasType,
    caseIota_preserves_hasType (brs := eqIotaBrs) (br := .var 1)
      lookupIndStrict_Eq_sig_zero lookupCtor_Eq_sig_zero
      eq_sig_wellFormed
      (by simp [Transport.Mltt.Weaken.eqCtor])
      (by simp [Transport.Mltt.Weaken.eqCtor]) hbr
      eqIotaCase_hasType⟩

end Transport.Mltt
