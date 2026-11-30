import Transport.Mltt.Dependent

import Transport.Mltt.BranchPiRename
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
