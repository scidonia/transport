import Transport.Mltt.ScopedSubst

set_option linter.deprecated false

/-!
# Renaming the depth-aware branch telescope

`Tm.rename` lifts the branch telescope one binder at a time, while both
`HasType.case` and `HasTypeDep.caseDep` type each branch at
`branchPi I c ctor params C`.  The telescope therefore reads its entry at
position `j` at depth `j` — the data parameters at that depth and the earlier
arguments as binders — and its tail at depth `L`.

That reading is what `branchTys`/`branchTy` do.  It commutes with renaming once
each raw argument type mentions only the data parameters and the arguments
before it, which is the ordering invariant `EnvBranchOrdered`.  The invariant is
not implied by `WellFormedSigFull`: the full-argument convention only bounds a
constructor argument type by the whole argument list.

The substitution counterpart is `branchPi_subst` in
`Transport.Mltt.BranchPiSubst`.
-/

namespace Transport.Mltt

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken

/-! ## The telescope-ordering invariant -/

/-- The raw constructor-argument types are read at increasing depths: the
entry at position `j` mentions only the data parameters and the `j` earlier
constructor arguments. -/
def BranchRawScoped (P : Nat) : List Tm → Nat → Prop
  | [], _ => True
  | T :: Ts, j => WellScoped (P + j) T ∧ BranchRawScoped P Ts (j + 1)

/-- Every constructor telescope in the environment is ordered. -/
def EnvBranchOrdered (env : Env) : Prop :=
  ∀ (I : Nat) (sig : IndSig), lookupInd env I = some sig →
    ∀ ctor ∈ sig.ctors,
      BranchRawScoped sig.params.length (branchRawTys I sig.params.length ctor) 0

/-! ## Renaming below a fixed number of binders -/

theorem branchVars_length (n : Nat) : (branchVars n).length = n := by
  simp [branchVars]

theorem branchDepthSub_length (params : List Tm) (j : Nat) :
    (branchDepthSub params j).length = params.length + j := by
  simp [branchDepthSub, branchVars]

/-- A term well scoped below `P` is unchanged by renaming below any deeper
binder. -/
theorem rename_upRenN_of_wellScoped_of_le {P m : Nat} (hPm : P ≤ m)
    {ρ : Nat → Nat} {t : Tm} (h : WellScoped P t) :
    Tm.rename (Tm.upRenN m ρ) t = t := by
  have hsplit : m = P + (m - P) := (Nat.add_sub_of_le hPm).symm
  rw [hsplit, ← upRenN_add]
  exact rename_upRenN_of_wellScoped (ρ := Tm.upRenN (m - P) ρ) t P h

/-- Shifting to depth `j` and renaming below `d + j` binders commute: the
result is the shift of the term renamed below `d` binders. -/
theorem rename_upRenN_shift_at (d j : Nat) (ρ : Nat → Nat) (t : Tm) :
    Tm.rename (Tm.upRenN (d + j) ρ) (Tm.shift j 0 t)
      = Tm.shift j 0 (Tm.rename (Tm.upRenN d ρ) t) := by
  simp only [Tm.shift]
  rw [rename_comp t (Tm.upRenN (d + j) ρ) (Tm.shiftSub j 0),
      rename_comp t (Tm.shiftSub j 0) (Tm.upRenN d ρ)]
  congr 1
  funext x
  simp only [Tm.shiftSub]
  by_cases hx : x < d
  · have h1 : x + j < d + j := by omega
    rw [if_neg (Nat.not_lt_zero x), upRenN_lt (d + j) ρ h1, upRenN_lt d ρ hx,
      if_neg (Nat.not_lt_zero x)]
  · have hxd : d ≤ x := Nat.le_of_not_lt hx
    have h1 : d + j ≤ x + j := by omega
    have hsub : x + j - (d + j) = x - d := by omega
    rw [if_neg (Nat.not_lt_zero x), upRenN_ge (d + j) ρ h1, upRenN_ge d ρ hxd,
      hsub, if_neg (Nat.not_lt_zero (ρ (x - d) + d))]
    omega

/-- Shifting above a threshold `c` and renaming below `d + L` binders
commute when the threshold is inside the renaming depth. -/
theorem rename_upRenN_shift_threshold (d c L : Nat) (ρ : Nat → Nat) (t : Tm)
    (hc : c ≤ d) :
    Tm.rename (Tm.upRenN (d + L) ρ) (Tm.shift L c t)
      = Tm.shift L c (Tm.rename (Tm.upRenN d ρ) t) := by
  simp only [Tm.shift]
  rw [rename_comp t (Tm.upRenN (d + L) ρ) (Tm.shiftSub L c),
      rename_comp t (Tm.shiftSub L c) (Tm.upRenN d ρ)]
  congr 1
  funext x
  simp only [Tm.shiftSub]
  by_cases hx : x < c
  · have h1 : x < d := by omega
    have h2 : x < d + L := by omega
    rw [if_pos hx, upRenN_lt (d + L) ρ h2, upRenN_lt d ρ h1, if_pos hx]
  · rw [if_neg hx]
    by_cases hx2 : x < d
    · have h2 : x + L < d + L := by omega
      rw [upRenN_lt (d + L) ρ h2, upRenN_lt d ρ hx2, if_neg hx]
    · have hxd : d ≤ x := Nat.le_of_not_lt hx2
      have h1 : d + L ≤ x + L := by omega
      have hsub : x + L - (d + L) = x - d := by omega
      rw [upRenN_ge (d + L) ρ h1, upRenN_ge d ρ hxd, hsub,
        if_neg (Nat.not_lt.mpr (by omega : c ≤ ρ (x - d) + d))]
      omega

/-- The depth substitution commutes with renaming. -/
theorem branchDepthSub_rename (params : List Tm) (j d : Nat) (ρ : Nat → Nat) :
    (branchDepthSub params j).map (Tm.rename (Tm.upRenN (d + j) ρ))
      = branchDepthSub (params.map (Tm.rename (Tm.upRenN d ρ))) j := by
  unfold branchDepthSub
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    exact rename_upRenN_shift_at d j ρ p
  · unfold branchVars
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' : x < j := by simpa using hx
    simp only [Function.comp, Tm.rename]
    rw [upRenN_lt (d + j) ρ (by omega)]

/-- A raw entry read at depth `j` renames with the outer renamer. -/
theorem branchEntry_rename {params : List Tm} {j : Nat} {T : Tm} {ρ : Nat → Nat}
    (hsc : WellScoped (params.length + j) T) :
    Tm.rename (Tm.upRenN j ρ) (branchEntry params j T)
      = branchEntry (params.map (Tm.rename ρ)) j T := by
  unfold branchEntry
  rw [rename_substMany, branchDepthSub_length]
  have hT : Tm.rename (Tm.upRenN (params.length + j) (Tm.upRenN j ρ)) T = T :=
    rename_upRenN_of_wellScoped (ρ := Tm.upRenN j ρ) T (params.length + j) hsc
  rw [hT]
  have h0 : Tm.upRenN (0 : Nat) ρ = ρ := rfl
  have hlist : (branchDepthSub params j).map (Tm.rename (Tm.upRenN j ρ))
      = branchDepthSub (params.map (Tm.rename (Tm.upRenN (0 : Nat) ρ))) j := by
    simpa only [Nat.zero_add] using branchDepthSub_rename params j 0 ρ
  rw [h0] at hlist
  rw [hlist]

/-- The argument list of the branch tail renames at the telescope depth. -/
theorem branchTyArgs_rename (I c d L : Nat) (ctor : CtorSig) (params : List Tm)
    (ρ : Nat → Nat) (hidx : ∀ i ∈ ctor.indices, WellScoped params.length i) :
    List.map (Tm.rename (Tm.upRenN (d + L) ρ))
        ([Tm.roll I c (params.map (Tm.shift L 0) ++ branchVars L)] ++
          List.reverse (List.map
            (substMany (params.map (Tm.shift L 0) ++ branchVars L)) ctor.indices))
      = [Tm.roll I c ((params.map (Tm.rename (Tm.upRenN d ρ))).map
              (Tm.shift L 0) ++ branchVars L)] ++
          List.reverse (List.map
            (substMany ((params.map (Tm.rename (Tm.upRenN d ρ))).map
              (Tm.shift L 0) ++ branchVars L)) ctor.indices) := by
  have hroll : (params.map (Tm.shift L 0) ++ branchVars L).map
      (Tm.rename (Tm.upRenN (d + L) ρ))
      = (params.map (Tm.rename (Tm.upRenN d ρ))).map (Tm.shift L 0) ++ branchVars L := by
    simpa only [branchDepthSub] using branchDepthSub_rename params L d ρ
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse]
  congr 1
  · simp only [Tm.rename]
    rw [hroll]
  · rw [List.map_map]
    refine congrArg List.reverse ?_
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp]
    rw [rename_substMany]
    have hlen2 : (List.map (Tm.shift L 0) params ++ branchVars L).length = params.length + L := by
      simp [branchVars_length]
    rw [hlen2]
    have hscope : WellScoped (params.length + L) i := (hidx i hi).mono (by omega)
    have hid : Tm.rename (Tm.upRenN (params.length + L) (Tm.upRenN (d + L) ρ)) i = i := by
      rw [upRenN_add]
      exact rename_upRenN_of_wellScoped_of_le (P := params.length + L)
        (m := params.length + L + (d + L)) (by omega) hscope
    rw [hid]
    rw [hroll]

/-- The branch tail renames at the telescope depth. -/
theorem branchTy_rename {I c d : Nat} {ctor : CtorSig} {params : List Tm} {C : Tm}
    {ρ : Nat → Nat} (hidx : ∀ i ∈ ctor.indices, WellScoped params.length i) :
    Tm.rename (Tm.upRenN (d + (ctor.paramTys.length + ctor.recArgs.length)) ρ)
        (branchTy I c ctor params C)
      = branchTy I c ctor (params.map (Tm.rename (Tm.upRenN d ρ)))
          (Tm.rename (Tm.upRenN (d + ctor.indices.length + 1) ρ) C) := by
  dsimp only [branchTy]
  rw [rename_substMany]
  have hlen : List.length ([Tm.roll I c (params.map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0) ++
        branchVars (ctor.paramTys.length + ctor.recArgs.length))] ++
      List.reverse (List.map
        (substMany (params.map (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) 0) ++
          branchVars (ctor.paramTys.length + ctor.recArgs.length))) ctor.indices))
      = ctor.indices.length + 1 := by
    simp
  rw [hlen]
  have hinner : Tm.rename (Tm.upRenN (ctor.indices.length + 1)
        (Tm.upRenN (d + (ctor.paramTys.length + ctor.recArgs.length)) ρ))
        (Tm.shift (ctor.paramTys.length + ctor.recArgs.length) (ctor.indices.length + 1) C)
      = Tm.shift (ctor.paramTys.length + ctor.recArgs.length) (ctor.indices.length + 1)
          (Tm.rename (Tm.upRenN (d + ctor.indices.length + 1) ρ) C) := by
    rw [upRenN_add]
    rw [show ctor.indices.length + 1 + (d + (ctor.paramTys.length + ctor.recArgs.length))
        = (d + ctor.indices.length + 1) + (ctor.paramTys.length + ctor.recArgs.length) by omega]
    exact rename_upRenN_shift_threshold (d + ctor.indices.length + 1) (ctor.indices.length + 1)
      (ctor.paramTys.length + ctor.recArgs.length) ρ C (by omega)
  rw [hinner]
  rw [branchTyArgs_rename I c d (ctor.paramTys.length + ctor.recArgs.length) ctor params ρ hidx]

/-- The `Π`-telescope renames, generalizing over the remaining raw entries. -/
theorem branchPiAux_rename {I c : Nat} {ctor : CtorSig} {P : Nat} {params : List Tm}
    (hplen : params.length = P)
    (hidx : ∀ i ∈ ctor.indices, WellScoped P i) :
    ∀ (Ts : List Tm) (j : Nat) (C : Tm) (ρ : Nat → Nat),
      Ts.length + j = ctor.paramTys.length + ctor.recArgs.length →
      BranchRawScoped P Ts j →
      Tm.rename (Tm.upRenN j ρ) (branchPiAux I c ctor params j Ts C)
        = branchPiAux I c ctor (params.map (Tm.rename ρ)) j Ts
            (Tm.rename (Tm.upRenN (ctor.indices.length + 1) ρ) C) := by
  intro Ts
  induction Ts with
  | nil =>
      intro j C ρ hlen hsc
      have hj : j = ctor.paramTys.length + ctor.recArgs.length := by
        simp only [List.length_nil, Nat.zero_add] at hlen
        omega
      subst hj
      have hidx' : ∀ i ∈ ctor.indices, WellScoped params.length i := by
        intro i hi
        rw [hplen]
        exact hidx i hi
      have h0 : Tm.upRenN (0 : Nat) ρ = ρ := rfl
      simp only [branchPiAux]
      simpa only [Nat.zero_add, h0] using
        (branchTy_rename (I := I) (c := c) (d := 0) (ctor := ctor)
          (params := params) (C := C) (ρ := ρ) hidx')
  | cons T Ts ih =>
      intro j C ρ hlen hsc
      obtain ⟨hT, hsc'⟩ := hsc
      have hlen' : Ts.length + (j + 1) = ctor.paramTys.length + ctor.recArgs.length := by
        simp only [List.length_cons] at hlen; omega
      have hT' : WellScoped (params.length + j) T := by
        rw [hplen]; exact hT
      have hEntry := branchEntry_rename (params := params) (j := j) (T := T) (ρ := ρ) hT'
      have hCont := ih (j + 1) C ρ hlen' hsc'
      simp only [branchPiAux, Tm.rename]
      rw [← Weaken.upRenN_succ]
      exact (congrArg (fun x =>
          Tm.pi x (Tm.rename (Tm.upRenN (j + 1) ρ)
            (branchPiAux I c ctor params (j + 1) Ts C))) hEntry).trans
        (congrArg (fun x =>
          Tm.pi (branchEntry (params.map (Tm.rename ρ)) j T) x) hCont)

/-- The branch type renames with the outer renamer. -/
theorem branchPi_rename {I c : Nat} {ctor : CtorSig} {P : Nat} {params : List Tm} {C : Tm}
    {ρ : Nat → Nat} (hplen : params.length = P)
    (hsc : BranchRawScoped P (branchRawTys I P ctor) 0)
    (hidx : ∀ i ∈ ctor.indices, WellScoped P i) :
    Tm.rename ρ (branchPi I c ctor params C)
      = branchPi I c ctor (params.map (Tm.rename ρ))
          (Tm.rename (Tm.upRenN (ctor.indices.length + 1) ρ) C) := by
  have hlen : (branchRawTys I P ctor).length + 0
      = ctor.paramTys.length + ctor.recArgs.length := by
    simp [branchRawTys]
  have hmain := branchPiAux_rename (I := I) (c := c) (ctor := ctor) (P := P)
    (params := params) hplen hidx (branchRawTys I P ctor) 0 C ρ hlen hsc
  have h0 : Tm.upRenN (0 : Nat) ρ = ρ := rfl
  rw [h0] at hmain
  unfold branchPi
  simp only [List.length_map, hplen]
  exact hmain

end Transport.Mltt
