import Transport.Mltt.Dependent

import Transport.Mltt.HasTypeRenameGeneral
import Transport.Mltt.SigIndexFull
import Transport.Mltt.TypingWellFormed

set_option linter.deprecated false

/-!
# Renaming for dependent elimination

`Tm.rename` lifts the branch telescope one binder at a time, while
`HasTypeDep.caseDep` types each branch at `branchPi I c ctor params C`.  The
telescope therefore reads its entry at position `j` at depth `j` — the data
parameters at that depth and the earlier arguments as binders — and its tail
at depth `L`.

That reading is what `branchTys`/`branchTy` do.  It commutes with renaming
once each raw argument type mentions only the data parameters and the
arguments before it, which is the ordering invariant `EnvBranchOrdered`.  The
invariant is not implied by `WellFormedSigFull`: the full-argument convention
only bounds a constructor argument type by the whole argument list.

The main result is `hasTypeDep_rename_general`.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt
open Transport.Mltt.Scoped
open Transport.Mltt.Weaken
open Transport.Mltt.Conventions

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

/-! ## Renaming `HasTypeDep` -/

theorem hasTypeDep_rename_general {env : Env} {Γ Δ : Ctx} {ρ : Nat → Nat}
    (hEnv : WellFormedEnv env) (hFull : WellFormedEnvFull env)
    (hArity : EnvIndexArity env) (hOrder : EnvBranchOrdered env)
    (hwk : Wk ρ Γ Δ) {t A : Tm} (h : HasTypeDep env Γ t A) :
    HasTypeDep env Δ (Tm.rename ρ t) (Tm.rename ρ A) := by
  have key : ∀ {Γ : Ctx} {t A : Tm}, HasTypeDep env Γ t A →
      ∀ (ρ : Nat → Nat) (Δ : Ctx), Wk ρ Γ Δ →
        HasTypeDep env Δ (Tm.rename ρ t) (Tm.rename ρ A) := by
    intro Γ t A h
    induction h with
    | ofHasType h' =>
        intro ρ Δ hwk
        exact HasTypeDep.ofHasType (hasType_rename_general hEnv hArity hwk h')
    | var Γ x A hx =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        exact HasTypeDep.var Δ (ρ x) (Tm.rename ρ A) (hwk x A hx)
    | sort Γ i =>
        intro ρ Δ _
        simpa [Tm.rename] using HasTypeDep.sort (env := env) Δ i
    | pi Γ A B i j hA hB ihA ihB =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have h1 : HasTypeDep env Δ (Tm.rename ρ A) (.sort i) := by
          simpa [Tm.rename] using ihA ρ Δ hwk
        have h2 : HasTypeDep env (Tm.rename ρ A :: Δ) (Tm.rename (Tm.upRen ρ) B)
            (.sort j) := by
          simpa [Tm.rename] using ihB (Tm.upRen ρ) (Tm.rename ρ A :: Δ) (Wk_extend hwk A)
        exact HasTypeDep.pi Δ (Tm.rename ρ A) (Tm.rename (Tm.upRen ρ) B) i j h1 h2
    | lam Γ A t B i hA ht ihA iht =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have h1 : HasTypeDep env Δ (Tm.rename ρ A) (.sort i) := by
          simpa [Tm.rename] using ihA ρ Δ hwk
        have h2 : HasTypeDep env (Tm.rename ρ A :: Δ) (Tm.rename (Tm.upRen ρ) t)
            (Tm.rename (Tm.upRen ρ) B) := by
          simpa [Tm.rename] using iht (Tm.upRen ρ) (Tm.rename ρ A :: Δ) (Wk_extend hwk A)
        exact HasTypeDep.lam Δ (Tm.rename ρ A) (Tm.rename (Tm.upRen ρ) t)
          (Tm.rename (Tm.upRen ρ) B) i h1 h2
    | app Γ t u A B ht hu iht ihu =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have h1 : HasTypeDep env Δ (Tm.rename ρ t)
            (.pi (Tm.rename ρ A) (Tm.rename (Tm.upRen ρ) B)) := by
          simpa [Tm.rename] using iht ρ Δ hwk
        have h2 : HasTypeDep env Δ (Tm.rename ρ u) (Tm.rename ρ A) := by
          simpa [Tm.rename] using ihu ρ Δ hwk
        have h := HasTypeDep.app Δ (Tm.rename ρ t) (Tm.rename ρ u)
          (Tm.rename ρ A) (Tm.rename (Tm.upRen ρ) B) h1 h2
        rw [subst0_eq_substMany] at h
        rw [subst0_eq_substMany, rename_substMany]
        simpa [Tm.upRenN] using h
    | ind Γ I sig args hsig hlen hargs ihargs =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hparams := sigParams_rename sig hwf args (by omega) ρ
        have hidxs := sigIndices_rename sig hwf args (by omega) ρ
        have hsplit :
            List.map (substMany (List.map (Tm.rename ρ) args)) sig.params ++
              List.map (substParams (List.take sig.params.length
                (List.map (Tm.rename ρ) args))) sig.indices
            = List.map (Tm.rename ρ)
                (List.map (substMany args) sig.params ++
                  List.map (substParams (List.take sig.params.length args)) sig.indices) := by
          rw [List.map_append, hparams, hidxs]
        refine HasTypeDep.ind Δ I sig (List.map (Tm.rename ρ) args) hsig ?_ ?_
        · simp only [List.length_map]; omega
        · intro i a A ha hA
          rw [hsplit, List.getElem?_map] at hA
          rw [List.getElem?_map] at ha
          cases harg : args[i]? with
          | none => simp [harg] at ha
          | some a0 =>
              simp [harg] at ha
              cases htyp : (List.map (substMany args) sig.params ++
                  List.map (substParams (List.take sig.params.length args)) sig.indices)[i]? with
              | none => simp [htyp] at hA
              | some A0 =>
                  simp [htyp] at hA
                  have h1 := ihargs i a0 A0 harg htyp ρ Δ hwk
                  cases ha
                  cases hA
                  exact h1
    | rollDep Γ I sig c ctor args hsig hctor hlen hp hct hrec ihp ihct ihrec =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have hwf : WellFormedSig sig := hEnv I sig (lookupInd_of_lookupIndStrict hsig)
        have hwfFull : WellFormedSigFull sig := hFull I sig (lookupInd_of_lookupIndStrict hsig)
        have hmem : ctor ∈ sig.ctors := mem_ctors_of_lookupCtor hctor
        have hlen' : List.length (List.map (Tm.rename ρ) args) =
            sig.params.length + ctor.paramTys.length + ctor.recArgs.length := by
          simp only [List.length_map]; omega
        have hgoal : List.map (Tm.rename ρ)
              (List.take sig.params.length args ++ List.map (substMany args) ctor.indices)
            = List.take sig.params.length (List.map (Tm.rename ρ) args) ++
                List.map (substMany (List.map (Tm.rename ρ) args)) ctor.indices := by
          rw [List.map_append, List.map_take, List.map_map]
          congr 1
          apply List.map_congr_left
          intro d hd
          exact (substMany_rename_of_wellScoped ρ args d
            (by rw [hlen]; exact (hwfFull.2.2 ctor hmem).2.1 d hd)).symm
        rw [hgoal]
        refine HasTypeDep.rollDep Δ I sig c ctor (List.map (Tm.rename ρ) args)
          hsig hctor hlen' ?_ ?_ ?_
        · intro i a A ha hA
          have hpEq := sigParams_rename sig hwf args (by omega) ρ
          rw [hpEq, List.getElem?_map] at hA
          rw [← List.map_take, List.getElem?_map] at ha
          cases harg : (List.take sig.params.length args)[i]? with
          | none => rw [harg] at ha; simp at ha
          | some a0 =>
              rw [harg] at ha
              simp only [Option.map_some, Option.some.injEq] at ha
              cases htyp : (List.map (substMany args) sig.params)[i]? with
              | none => rw [htyp] at hA; simp at hA
              | some A0 =>
                  rw [htyp] at hA
                  simp only [Option.map_some, Option.some.injEq] at hA
                  have h1 := ihp i a0 A0 harg htyp ρ Δ hwk
                  rw [ha] at h1
                  rw [hA] at h1
                  exact h1
        · intro i a A ha hA
          have htEq := ctorParams_rename hwf hctor args hlen ρ
          rw [htEq, List.getElem?_map] at hA
          rw [← List.map_drop, ← List.map_take, List.getElem?_map] at ha
          cases harg : (List.take ctor.paramTys.length
              (List.drop sig.params.length args))[i]? with
          | none => rw [harg] at ha; simp at ha
          | some a0 =>
              rw [harg] at ha
              simp only [Option.map_some, Option.some.injEq] at ha
              cases htyp : (List.map (substMany args) ctor.paramTys)[i]? with
              | none => rw [htyp] at hA; simp at hA
              | some A0 =>
                  rw [htyp] at hA
                  simp only [Option.map_some, Option.some.injEq] at hA
                  have h1 := ihct i a0 A0 harg htyp ρ Δ hwk
                  rw [ha] at h1
                  rw [hA] at h1
                  exact h1
        · intro i r idxs hr hidxr
          rw [← List.map_drop, ← List.map_drop, List.getElem?_map] at hr
          cases harg : (List.drop ctor.paramTys.length
              (List.drop sig.params.length args))[i]? with
          | none => rw [harg] at hr; simp at hr
          | some r0 =>
              rw [harg] at hr
              simp only [Option.map_some, Option.some.injEq] at hr
              have h1 := ihrec i r0 idxs harg hidxr ρ Δ hwk
              have hidxMap : List.map (Tm.rename ρ)
                    (List.take sig.params.length args ++ List.map (substMany args) idxs)
                  = List.take sig.params.length (List.map (Tm.rename ρ) args) ++
                      List.map (substMany (List.map (Tm.rename ρ) args)) idxs := by
                rw [List.map_append, List.map_take, List.map_map]
                congr 1
                apply List.map_congr_left
                intro t ht
                have hscIdx : WellScoped args.length t := by
                  rw [hlen]
                  exact (hwfFull.2.2 ctor hmem).2.2 idxs
                    (List.mem_iff_getElem?.mpr ⟨i, hidxr⟩) t ht
                exact (substMany_rename_of_wellScoped ρ args t hscIdx).symm
              have h1' : HasTypeDep env Δ (Tm.rename ρ r0)
                  (.ind I (List.take sig.params.length (List.map (Tm.rename ρ) args) ++
                    List.map (substMany (List.map (Tm.rename ρ) args)) idxs)) := by
                simpa [Tm.rename, hidxMap] using h1
              rw [hr] at h1'
              exact h1'
    | caseDep Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch
        ihscrut ihmotive ihbranch =>
        intro ρ Δ hwk
        simp only [Tm.rename]
        have hlist : lookupInd env I = some sig := lookupInd_of_lookupIndStrict hsig
        have hwf : WellFormedSig sig := hEnv I sig hlist
        have hsigArity : SigIndexArity sig := hArity I sig hlist
        have hlen' : List.length (List.map (Tm.rename ρ) args)
            = sig.params.length + sig.indices.length := by
          simp only [List.length_map]; omega
        have hscrut' : HasTypeDep env Δ (Tm.rename ρ scrut)
            (.ind I (List.map (Tm.rename ρ) args)) := by
          simpa [Tm.rename] using ihscrut ρ Δ hwk
        have hidx : List.map (substParams (List.map (Tm.rename ρ)
              (List.take sig.params.length args))) sig.indices
            = List.map (Tm.rename ρ)
                (List.map (substParams (List.take sig.params.length args)) sig.indices) := by
          rw [List.map_take]
          exact sigIndices_rename sig hwf args (by omega) ρ
        have hmotive' : HasTypeDep env
            (caseMotiveCtx Δ I sig (List.take sig.params.length (List.map (Tm.rename ρ) args)))
            (Tm.rename (Tm.upRenN (n + 1) ρ) C) (.sort i) := by
          have hw := caseMotiveCtx_wk_gen (ρ := ρ) hwk I sig
            (List.take sig.params.length args) hidx
          have hw' : Wk (Tm.upRenN (n + 1) ρ)
              (caseMotiveCtx Γ I sig (List.take sig.params.length args))
              (caseMotiveCtx Δ I sig
                (List.take sig.params.length (List.map (Tm.rename ρ) args))) := by
            rw [hn, ← List.map_take]
            exact hw
          simpa [Tm.rename] using ihmotive (Tm.upRenN (n + 1) ρ) _ hw'
        have hbrs' : List.length (List.map (Tm.rename ρ) brs) = sig.ctors.length := by
          simp only [List.length_map]; omega
        have hres : Tm.rename ρ
              (substMany ([scrut] ++ List.reverse (List.drop sig.params.length args)) C)
            = substMany ([Tm.rename ρ scrut] ++
                List.reverse (List.drop sig.params.length (List.map (Tm.rename ρ) args)))
                (Tm.rename (Tm.upRenN (n + 1) ρ) C) := by
          have hlenx : List.length ([scrut] ++ List.reverse (List.drop sig.params.length args))
              = n + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_reverse, List.length_drop]
            omega
          have hxs : List.map (Tm.rename ρ)
                ([scrut] ++ List.reverse (List.drop sig.params.length args))
              = [Tm.rename ρ scrut] ++
                  List.reverse (List.drop sig.params.length (List.map (Tm.rename ρ) args)) := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse,
              List.map_drop]
          rw [rename_substMany, hlenx, hxs]
        rw [hres]
        refine HasTypeDep.caseDep Δ I n sig (Tm.rename ρ scrut)
          (Tm.rename (Tm.upRenN (n + 1) ρ) C) (List.map (Tm.rename ρ) brs) i
          (List.map (Tm.rename ρ) args) hsig hn hlen' hscrut' hmotive' hbrs' ?_
        intro c ctor br' hctor hbr'
        obtain ⟨br, hbr, hbrEq⟩ := branch_map hbr'
        have hb' := ihbranch c ctor br hctor hbr ρ Δ hwk
        have hmem : ctor ∈ sig.ctors := mem_ctors_of_lookupCtor hctor
        have hsc : BranchRawScoped sig.params.length
            (branchRawTys I sig.params.length ctor) 0 := hOrder I sig hlist ctor hmem
        have hidxTor : ∀ k ∈ ctor.indices, WellScoped sig.params.length k :=
          (wellFormedSig_ctor hwf hctor).2.1
        have hbpi := branchPi_rename (I := I) (c := c) (ctor := ctor)
          (P := sig.params.length) (params := List.take sig.params.length args)
          (C := C) (ρ := ρ) (by simp only [List.length_take]; omega) hsc hidxTor
        rw [hbpi] at hb'
        have harity : ctor.indices.length = sig.indices.length :=
          hsigArity c ctor hctor
        rw [List.map_take, harity, ← hn] at hb'
        rw [← hbrEq]
        exact hb'
  exact key h ρ Δ hwk

/-! ## The invariant is inhabited -/

theorem envBranchOrdered_Unit : EnvBranchOrdered [Unit_sig] := by
  intro I sig h ctor hc
  cases I with
  | zero =>
      have hI : lookupInd [Unit_sig] 0 = some Unit_sig := rfl
      rw [hI] at h
      injection h with hs
      subst hs
      have hc' : ctor = Unit_sig.ctors[0] := by
        simpa [Unit_sig, List.mem_singleton] using hc
      subst hc'
      show BranchRawScoped 0 [Tm.sort 1] 0
      exact ⟨WellScoped.sort, trivial⟩
  | succ n =>
      have hnone : lookupInd [Unit_sig] (n + 1) = none := rfl
      rw [hnone] at h
      simp at h

theorem envBranchOrdered_conventions :
    EnvBranchOrdered [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig] := by
  intro I sig h ctor hc
  cases I with
  | zero =>
      have hI : lookupInd [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig] 0
          = some NatDep_sig := rfl
      rw [hI] at h
      injection h with hs
      subst hs
      have hc' : ctor = NatDep_sig.ctors[0] ∨ ctor = NatDep_sig.ctors[1] := by
        simpa [NatDep_sig, List.mem_cons] using hc
      rcases hc' with rfl | rfl
      · show BranchRawScoped 0 [] 0
        trivial
      · show BranchRawScoped 0 [Tm.ind 0 []] 0
        exact ⟨WellScoped.ind (by intro a ha; simp at ha), trivial⟩
  | succ I =>
      cases I with
      | zero =>
          have hI : lookupInd [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig] 1
              = some VecDep_sig := rfl
          rw [hI] at h
          injection h with hs
          subst hs
          have hc' : ctor = VecDep_sig.ctors[0] ∨ ctor = VecDep_sig.ctors[1] := by
            simpa [VecDep_sig, List.mem_cons] using hc
          rcases hc' with rfl | rfl
          · show BranchRawScoped 1 [] 0
            trivial
          · show BranchRawScoped 1
              [Tm.ind 0 [], Tm.var 0, Tm.ind 1 [Tm.var 0, Tm.var 1]] 0
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact WellScoped.ind (by intro a ha; simp at ha)
            · exact WellScoped.var (by omega)
            · exact WellScoped.ind (by
                intro a ha
                have ha' : a = Tm.var 0 ∨ a = Tm.var 1 := by simpa using ha
                rcases ha' with rfl | rfl
                · exact WellScoped.var (by omega)
                · exact WellScoped.var (by omega))
            · trivial
      | succ I =>
          cases I with
          | zero =>
              have hI : lookupInd [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig] 2
                  = some FinDep_sig := rfl
              rw [hI] at h
              injection h with hs
              subst hs
              have hc' : ctor = FinDep_sig.ctors[0] ∨ ctor = FinDep_sig.ctors[1] := by
                simpa [FinDep_sig, List.mem_cons] using hc
              rcases hc' with rfl | rfl
              · show BranchRawScoped 0 [Tm.ind 0 []] 0
                exact ⟨WellScoped.ind (by intro a ha; simp at ha), trivial⟩
              · show BranchRawScoped 0 [Tm.ind 0 [], Tm.ind 2 [Tm.var 0]] 0
                refine ⟨?_, ?_, ?_⟩
                · exact WellScoped.ind (by intro a ha; simp at ha)
                · exact WellScoped.ind (by
                    intro a ha
                    have ha' : a = Tm.var 0 := by simpa using ha
                    subst ha'
                    exact WellScoped.var (by omega))
                · trivial
          | succ I =>
              cases I with
              | zero =>
                  have hI : lookupInd [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig] 3
                      = some EqDep_sig := rfl
                  rw [hI] at h
                  injection h with hs
                  subst hs
                  have hc' : ctor = EqDep_sig.ctors[0] := by
                    simpa [EqDep_sig, List.mem_singleton] using hc
                  subst hc'
                  show BranchRawScoped 2 [] 0
                  trivial
              | succ n =>
                  have hnone : lookupInd [NatDep_sig, VecDep_sig, FinDep_sig, EqDep_sig]
                      (n + 4) = none := rfl
                  rw [hnone] at h
                  simp at h

end Transport.Mltt.Dependent
