/-
# Finite stuttering

`Bisim` is lockstep: one source step must match one residual step.  Supercompilation
can introduce finite administrative/residual steps, so this module adds a bounded
stutter relation beside it.

`StutterBisim P Q k n p q` allows at most `k` residual stutter steps over the
remaining run.  The budget decreases only by the stutter steps taken, and the
zero-stutter case is the lockstep `Bisim`.
-/
import Transport.Action

namespace Transport.Action

universe u

/-- `ReachWithin P k p q`: `q` is reached from `p` in at most `k` `P` steps. -/
inductive ReachWithin {Result : Type u} (P : Process Result) :
    Nat → P.Config → P.Config → Prop
  | refl (p : P.Config) : ReachWithin P 0 p p
  | step {k : Nat} {p q r : P.Config} (h : P.step p = some q)
      (rest : ReachWithin P k q r) : ReachWithin P (k + 1) p r

/-- Bounded residual-side stuttering.  `k` stutter steps are allowed before each
source step; the zero-stutter case is the lockstep `Bisim`. -/
def StutterBisim {Result : Type u} (P Q : Process Result) :
    Nat → Nat → P.Config → Q.Config → Prop
  | 0, n, p, q => Bisim P Q n p q
  | _ + 1, 0, _, _ => True
  | k + 1, n + 1, p, q =>
      ∃ j, j ≤ k + 1 ∧ ∃ q', ReachWithin Q j q q' ∧
        match P.step p, Q.step q' with
        | none, none => P.obs p = Q.obs q'
        | some p', some q'' => StutterBisim P Q (k + 1 - j) n p' q''
        | _, _ => False

/-- Finite stuttering: some finite bound exists. -/
def FiniteStutterBisim {Result : Type u} (P Q : Process Result) :
    Nat → P.Config → Q.Config → Prop :=
  fun n p q => ∃ k, StutterBisim P Q k n p q

theorem stutterBisim_zero {Result : Type u} {P Q : Process Result} {n : Nat}
    {p : P.Config} {q : Q.Config} :
    StutterBisim P Q 0 n p q ↔ Bisim P Q n p q := by
  simp [StutterBisim]

/-- A lockstep bisimulation is a bounded-stutter bisimulation, for any bound. -/
theorem bisim_stutter {Result : Type u} {P Q : Process Result} {k n : Nat}
    {p : P.Config} {q : Q.Config} (h : Bisim P Q n p q) :
    StutterBisim P Q k n p q := by
  induction n generalizing p q k with
  | zero =>
      cases k with
      | zero => exact h
      | succ k => trivial
  | succ n ih =>
      cases k with
      | zero => exact h
      | succ k =>
          rw [Bisim] at h
          split at h
          · rename_i hp hq
            refine ⟨0, Nat.zero_le _, q, ReachWithin.refl q, ?_⟩
            simp [hp, hq, h]
          · rename_i p' q' hp hq
            refine ⟨0, Nat.zero_le _, q, ReachWithin.refl q, ?_⟩
            simp [hp, hq]
            exact ih h
          · contradiction

theorem bisim_finite {Result : Type u} {P Q : Process Result} {n : Nat}
    {p : P.Config} {q : Q.Config} (h : Bisim P Q n p q) :
    FiniteStutterBisim P Q n p q :=
  ⟨0, bisim_stutter h⟩

/-- A proof-carrying fold with finite residual stuttering. -/
structure StutterFoldCert {Result : Type u} (P Q : Process Result)
    (measure : Q.Config → Nat) (stutter : Nat) (p : P.Config) (q : Q.Config) where
  p' : P.Config
  q' : Q.Config
  step_p : P.step p = some p'
  step_q : Q.step q = some q'
  bisim : ∀ n, StutterBisim P Q stutter n p q
  guarded : measure q' < measure q

/-- A lockstep fold certificate is a zero-stutter fold certificate. -/
def FoldCert.toStutter {Result : Type u} {P Q : Process Result}
    {measure : Q.Config → Nat} {p : P.Config} {q : Q.Config}
    (cert : FoldCert P Q measure p q) (stutter : Nat) :
    StutterFoldCert P Q measure stutter p q where
  p' := cert.p'
  q' := cert.q'
  step_p := cert.step_p
  step_q := cert.step_q
  bisim := fun n => bisim_stutter (cert.bisim n)
  guarded := cert.guarded

namespace StutterExample

def source : Process Nat where
  Config := Unit
  step := fun _ => none
  obs := fun _ => some 0

def residual : Process Nat where
  Config := Bool
  step := fun b => if b then some false else none
  obs := fun _ => some 0

theorem one_stutter :
    StutterBisim source residual 1 1 () true := by
  refine ⟨1, by decide, false, ?_, ?_⟩
  · exact ReachWithin.step (P := residual) rfl (ReachWithin.refl (P := residual) false)
  · simp [source, residual]

theorem finite_one : FiniteStutterBisim source residual 1 () true :=
  ⟨1, one_stutter⟩

theorem lockstep_fails : ¬ Bisim source residual 1 () true := by
  simp [Bisim, source, residual]

end StutterExample

end Transport.Action
