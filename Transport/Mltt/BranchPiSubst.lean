import Transport.Mltt.BranchPiRename
import Transport.Mltt.CaseMotiveCtxWk

set_option linter.deprecated false

/-!
# Substitution for the depth-aware branch telescope

`branchTys`/`branchTy`/`branchPi` read the constructor argument telescope at
the depths of its own binders: the entry at position `j` sees the data
parameters shifted to depth `j` and the `j` earlier arguments as binders.  The
renaming theorem `branchPi_rename` (in `Transport.Mltt.BranchPiRename`) moves a
renaming through that reading.  This file proves the corresponding substitution
theorem `branchPi_subst`: a substitution `σ` replaces the parameters by
`params.map (Tm.subst σ)`, reads each entry at the same depth through the
lifted substitution `Tm.upSubN j σ`, and reaches the motive under the
`indices.length + 1` binders of the case motive.  Both `HasType.case` and
`HasTypeDep.caseDep` use it on their branches.

The reading at depth `j` is undone by `branchDepthSub_subst`: mapping the
depth substitution over the parameters commutes with lifting the substitution
to that depth, so the ordering invariant `BranchRawScoped` is what lets the
entry-wise step go through.  The tail is read at the telescope depth
`L = paramTys.length + recArgs.length`; the motive's context variables are
moved past that depth with `Tm.upSubN (d + L) σ`, and the case-motive binders
are preserved by lifting `n + 1` binders.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Weaken

/-! ## Substitution algebra at a depth -/

/-- Below depth `m` a lifted substitution keeps the variable. -/
theorem upSubN_lt (m : Nat) (σ : Nat → Tm) {x : Nat} (hx : x < m) :
    Tm.upSubN m σ x = Tm.var x := by
  revert x
  induction m with
  | zero =>
      intro x hx
      exact absurd hx (Nat.not_lt_zero x)
  | succ m ih =>
      intro x hx
      cases x with
      | zero => rfl
      | succ y =>
          have hy : y < m := by omega
          rw [Weaken.upSubN_succ]
          simp only [Tm.upSub]
          rw [ih hy]
          simp only [Tm.shift, Tm.rename, Tm.shiftSub]
          rw [if_neg (Nat.not_lt_zero y)]

/-- At depth `m` the lifted substitution shifts the term substituted for the
variable below it. -/
theorem upSubN_add_shift (m : Nat) (σ : Nat → Tm) (k : Nat) :
    Tm.upSubN m σ (m + k) = Tm.shift m 0 (σ k) := by
  induction m with
  | zero => simpa only [Tm.upSubN, Nat.zero_add] using (shift_zero (σ k)).symm
  | succ m ih =>
      have hidx : m + 1 + k = (m + k) + 1 := by omega
      rw [hidx, Weaken.upSubN_succ]
      simp only [Tm.upSub]
      rw [ih, shift_shift_local 1 m]
      rw [show 1 + m = m + 1 by omega]

/-- Lifting a substitution twice composes the depths. -/
theorem upSubN_add (a b : Nat) (σ : Nat → Tm) :
    Tm.upSubN a (Tm.upSubN b σ) = Tm.upSubN (a + b) σ := by
  induction a with
  | zero => simp [Tm.upSubN]
  | succ a ih =>
      rw [Weaken.upSubN_succ, ih, ← Weaken.upSubN_succ]
      rw [show a + b + 1 = a + 1 + b by omega]

/-- The identity depth substitution is the substitution itself. -/
theorem upSubN_zero (σ : Nat → Tm) : Tm.upSubN 0 σ = σ := rfl

/-- Shifting below a threshold and then at zero composes to a single shift. -/
theorem shift_shift_of_le {c d L : Nat} (hc : c ≤ d) (t : Tm) :
    Tm.shift L c (Tm.shift d 0 t) = Tm.shift (d + L) 0 t := by
  simp only [Tm.shift]
  rw [Weaken.rename_comp]
  congr 1
  funext k
  rw [shiftSub_zero_eq d k, shiftSub_zero_eq (d + L) k]
  simp only [Tm.shiftSub]
  rw [if_neg (by omega : ¬ k + d < c)]
  omega

/-- Substituting a telescopic list into its own shift removes both. -/
theorem substMany_shift_self (xs : List Tm) (t : Tm) :
    substMany xs (Tm.shift xs.length 0 t) = t := by
  rw [substMany_eq_subst, Tm.shift, Weaken.subst_rename]
  have hfun : (fun x => substFun xs (Tm.shiftSub xs.length 0 x)) = Tm.var := by
    funext x
    rw [shiftSub_zero_eq xs.length x]
    unfold substFun
    rw [List.getElem?_eq_none (by omega : xs.length ≤ x + xs.length)]
    simp
  rw [hfun]
  exact Subst.subst_var t

/-- Substituting under a telescopic substitution pushes the outer substitution
into the argument list and lifts it to the telescope depth. -/
theorem subst_substMany (τ : Nat → Tm) (xs : List Tm) (t : Tm) :
    Tm.subst τ (substMany xs t)
      = substMany (xs.map (Tm.subst τ)) (Tm.subst (Tm.upSubN xs.length τ) t) := by
  simp only [substMany_eq_subst, Subst.subst_subst]
  congr 1
  funext x
  by_cases hx : x < xs.length
  · have hx' : x < (xs.map (Tm.subst τ)).length := by simpa using hx
    rw [upSubN_lt xs.length τ hx]
    simp only [Tm.subst]
    unfold substFun
    rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hx']
    simp [List.getElem_map]
  · have hge : xs.length ≤ x := Nat.le_of_not_lt hx
    have hup : Tm.upSubN xs.length τ x
        = Tm.shift xs.length 0 (τ (x - xs.length)) := by
      have h := upSubN_add_shift xs.length τ (x - xs.length)
      rwa [Nat.add_sub_of_le hge] at h
    have hL : Tm.subst τ (substFun xs x) = τ (x - xs.length) := by
      unfold substFun
      rw [List.getElem?_eq_none hge]
      simp only [Tm.subst]
    rw [hup, hL, ← substMany_eq_subst]
    simpa [List.length_map] using
      (substMany_shift_self (xs.map (Tm.subst τ)) (τ (x - xs.length))).symm

/-- A substitution lifted to a threshold keeps the binders below the threshold
and shifts the ambient substitution past them. -/
theorem subst_upSubN_shift_threshold (d c L : Nat) (σ : Nat → Tm) (t : Tm)
    (hc : c ≤ d) :
    Tm.subst (Tm.upSubN (d + L) σ) (Tm.shift L c t)
      = Tm.shift L c (Tm.subst (Tm.upSubN d σ) t) := by
  simp only [Tm.shift]
  rw [Weaken.subst_rename, Weaken.rename_subst]
  congr 1
  funext x
  by_cases hx : x < c
  · have hxd : x < d := by omega
    have hxL : x < d + L := by omega
    have hsx : Tm.shiftSub L c x = x := by simp [Tm.shiftSub, hx]
    rw [hsx, upSubN_lt (d + L) σ hxL, upSubN_lt d σ hxd]
    simp [Tm.rename, Tm.shiftSub, hx]
  · have hsx : Tm.shiftSub L c x = x + L := by simp [Tm.shiftSub, hx]
    rw [hsx]
    by_cases hxd : x < d
    · rw [upSubN_lt (d + L) σ (by omega), upSubN_lt d σ hxd]
      simp [Tm.rename, Tm.shiftSub, hx]
    · have hge : d ≤ x := Nat.le_of_not_lt hxd
      have h1 : Tm.upSubN (d + L) σ (x + L)
          = Tm.shift (d + L) 0 (σ (x - d)) := by
        have hxeq : x + L = (d + L) + (x - d) := by omega
        rw [hxeq, upSubN_add_shift]
      have h2 : Tm.upSubN d σ x = Tm.shift d 0 (σ (x - d)) := by
        have h := upSubN_add_shift d σ (x - d)
        rwa [Nat.add_sub_of_le hge] at h
      rw [h1, h2]
      simpa only [Tm.shift] using
        (shift_shift_of_le (c := c) (d := d) (L := L) hc (σ (x - d))).symm

/-! ## The depth substitution -/

/-- The depth substitution maps to the substitution lifted to its depth. -/
theorem branchDepthSub_subst (params : List Tm) (j d : Nat) (σ : Nat → Tm) :
    (branchDepthSub params j).map (Tm.subst (Tm.upSubN (d + j) σ))
      = branchDepthSub (params.map (Tm.subst (Tm.upSubN d σ))) j := by
  unfold branchDepthSub
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    exact subst_upSubN_shift_threshold d 0 j σ p (Nat.zero_le d)
  · unfold branchVars
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' : x < j := by simpa using hx
    simp only [Function.comp, Tm.subst]
    rw [upSubN_lt (d + j) σ (by omega)]

/-! ## The telescope entries -/

/-- A raw entry read at depth `j` substitutes with the lifted substitution. -/
theorem branchEntry_subst {params : List Tm} {j : Nat} {T : Tm} {σ : Nat → Tm}
    (hsc : WellScoped (params.length + j) T) :
    Tm.subst (Tm.upSubN j σ) (branchEntry params j T)
      = branchEntry (params.map (Tm.subst σ)) j T := by
  unfold branchEntry
  have hargs : WellScoped (branchDepthSub params j).length T := by
    rw [branchDepthSub_length]
    exact hsc
  rw [← substMany_subst_of_wellScoped (Tm.upSubN j σ) (branchDepthSub params j) T hargs]
  have h := branchDepthSub_subst params j 0 σ
  simp only [Nat.zero_add, upSubN_zero] at h
  rw [h]

/-- The argument list of the branch tail substitutes at the telescope depth. -/
theorem branchTyArgs_subst (I c d L : Nat) (ctor : CtorSig) (params : List Tm)
    (σ : Nat → Tm) (hidx : ∀ i ∈ ctor.indices, WellScoped params.length i) :
    List.map (Tm.subst (Tm.upSubN (d + L) σ))
        ([Tm.roll I c (params.map (Tm.shift L 0) ++ branchVars L)] ++
          List.reverse (List.map
            (substMany (params.map (Tm.shift L 0) ++ branchVars L)) ctor.indices))
      = [Tm.roll I c ((params.map (Tm.subst (Tm.upSubN d σ))).map
              (Tm.shift L 0) ++ branchVars L)] ++
          List.reverse (List.map
            (substMany ((params.map (Tm.subst (Tm.upSubN d σ))).map
              (Tm.shift L 0) ++ branchVars L)) ctor.indices) := by
  have hroll : (params.map (Tm.shift L 0) ++ branchVars L).map
      (Tm.subst (Tm.upSubN (d + L) σ))
      = (params.map (Tm.subst (Tm.upSubN d σ))).map (Tm.shift L 0) ++ branchVars L := by
    simpa only [branchDepthSub] using branchDepthSub_subst params L d σ
  have hlen2 : (params.map (Tm.shift L 0) ++ branchVars L).length
      = params.length + L := by
    simp [branchVars_length]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse]
  congr 1
  · simp only [Tm.subst]
    rw [hroll]
  · rw [List.map_map]
    refine congrArg List.reverse ?_
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp]
    have hsc : WellScoped (params.map (Tm.shift L 0) ++ branchVars L).length i := by
      rw [hlen2]
      exact (hidx i hi).mono (by omega)
    rw [← substMany_subst_of_wellScoped (Tm.upSubN (d + L) σ)
      (params.map (Tm.shift L 0) ++ branchVars L) i hsc]
    rw [hroll]

/-- The branch tail substitutes at the telescope depth. -/
theorem branchTy_subst {I c d : Nat} {ctor : CtorSig} {params : List Tm} {C : Tm}
    {σ : Nat → Tm} (hidx : ∀ i ∈ ctor.indices, WellScoped params.length i) :
    Tm.subst (Tm.upSubN (d + (ctor.paramTys.length + ctor.recArgs.length)) σ)
        (branchTy I c ctor params C)
      = branchTy I c ctor (params.map (Tm.subst (Tm.upSubN d σ)))
          (Tm.subst (Tm.upSubN (d + ctor.indices.length + 1) σ) C) := by
  dsimp only [branchTy]
  rw [subst_substMany]
  have hlen : ([Tm.roll I c (params.map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0) ++
        branchVars (ctor.paramTys.length + ctor.recArgs.length))] ++
      List.reverse (List.map
        (substMany (params.map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0) ++
          branchVars (ctor.paramTys.length + ctor.recArgs.length))) ctor.indices)).length
      = ctor.indices.length + 1 := by
    simp
  rw [hlen]
  have hinner : Tm.subst (Tm.upSubN (ctor.indices.length + 1)
        (Tm.upSubN (d + (ctor.paramTys.length + ctor.recArgs.length)) σ))
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length)
          (ctor.indices.length + 1) C)
      = Tm.shift (ctor.paramTys.length + ctor.recArgs.length)
          (ctor.indices.length + 1)
          (Tm.subst (Tm.upSubN (d + ctor.indices.length + 1) σ) C) := by
    rw [upSubN_add]
    rw [show ctor.indices.length + 1 + (d + (ctor.paramTys.length + ctor.recArgs.length))
        = d + ctor.indices.length + 1 + (ctor.paramTys.length + ctor.recArgs.length) by omega]
    exact subst_upSubN_shift_threshold (d + ctor.indices.length + 1)
      (ctor.indices.length + 1) (ctor.paramTys.length + ctor.recArgs.length) σ C (by omega)
  rw [hinner]
  rw [branchTyArgs_subst I c d (ctor.paramTys.length + ctor.recArgs.length) ctor params σ hidx]

/-- The `Π`-telescope substitutes, generalizing over the remaining raw entries. -/
theorem branchPiAux_subst {I c : Nat} {ctor : CtorSig} {P : Nat} {params : List Tm}
    (hplen : params.length = P)
    (hidx : ∀ i ∈ ctor.indices, WellScoped P i) :
    ∀ (Ts : List Tm) (j : Nat) (C : Tm) (σ : Nat → Tm),
      Ts.length + j = ctor.paramTys.length + ctor.recArgs.length →
      BranchRawScoped P Ts j →
      Tm.subst (Tm.upSubN j σ) (branchPiAux I c ctor params j Ts C)
        = branchPiAux I c ctor (params.map (Tm.subst σ)) j Ts
            (Tm.subst (Tm.upSubN (ctor.indices.length + 1) σ) C) := by
  intro Ts
  induction Ts with
  | nil =>
      intro j C σ hlen hsc
      have hj : j = ctor.paramTys.length + ctor.recArgs.length := by
        simp only [List.length_nil, Nat.zero_add] at hlen
        omega
      subst hj
      have hidx' : ∀ i ∈ ctor.indices, WellScoped params.length i := by
        intro i hi
        rw [hplen]
        exact hidx i hi
      simp only [branchPiAux]
      simpa only [Nat.zero_add, upSubN_zero] using
        (branchTy_subst (I := I) (c := c) (d := 0) (ctor := ctor)
          (params := params) (C := C) (σ := σ) hidx')
  | cons T Ts ih =>
      intro j C σ hlen hsc
      obtain ⟨hT, hsc'⟩ := hsc
      have hlen' : Ts.length + (j + 1) = ctor.paramTys.length + ctor.recArgs.length := by
        simp only [List.length_cons] at hlen; omega
      have hT' : WellScoped (params.length + j) T := by
        rw [hplen]; exact hT
      have hEntry := branchEntry_subst (params := params) (j := j) (T := T) (σ := σ) hT'
      have hCont := ih (j + 1) C σ hlen' hsc'
      simp only [branchPiAux, Tm.subst]
      rw [← Weaken.upSubN_succ]
      exact (congrArg (fun x =>
          Tm.pi x (Tm.subst (Tm.upSubN (j + 1) σ)
            (branchPiAux I c ctor params (j + 1) Ts C))) hEntry).trans
        (congrArg (fun x =>
          Tm.pi (branchEntry (params.map (Tm.subst σ)) j T) x) hCont)

/-- The branch type substitutes with the ambient substitution. -/
theorem branchPi_subst {I c : Nat} {ctor : CtorSig} {P : Nat} {params : List Tm} {C : Tm}
    {σ : Nat → Tm} (hP : params.length = P)
    (hOrder : BranchRawScoped P (branchRawTys I P ctor) 0)
    (hidx : ∀ i ∈ ctor.indices, WellScoped P i) :
    Tm.subst σ (branchPi I c ctor params C)
      = branchPi I c ctor (params.map (Tm.subst σ))
          (Tm.subst (Tm.upSubN (ctor.indices.length + 1) σ) C) := by
  have hlen : (branchRawTys I P ctor).length + 0
      = ctor.paramTys.length + ctor.recArgs.length := by
    simp [branchRawTys]
  have hmain := branchPiAux_subst (I := I) (c := c) (ctor := ctor) (P := P)
    (params := params) hP hidx (branchRawTys I P ctor) 0 C σ hlen hOrder
  unfold branchPi
  simpa only [List.length_map, hP, upSubN_zero] using hmain

end Transport.Mltt.Dependent
