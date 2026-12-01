import Transport.Certificate

namespace Transport.ResidualProtocol

open Transport.Certificate

universe u

inductive Term (α : Type u) where
  | atom (x : α)
  | nil
  | cons (head tail : Term α)
  | pair (fst snd : Term α)
  deriving DecidableEq, Repr

namespace Term

def size {α : Type u} : Term α → Nat
  | .atom _ => 1
  | .nil => 1
  | .cons h t => h.size + t.size + 1
  | .pair a b => a.size + b.size + 1

inductive Subterm {α : Type u} : Term α → Term α → Prop
  | cons_head (h t : Term α) : Subterm h (.cons h t)
  | cons_tail (h t : Term α) : Subterm t (.cons h t)
  | pair_fst (a b : Term α) : Subterm a (.pair a b)
  | pair_snd (a b : Term α) : Subterm b (.pair a b)
  | trans {a b c : Term α} : Subterm a b → Subterm b c → Subterm a c

theorem size_lt {α : Type u} {a b : Term α} (h : Subterm a b) :
    a.size < b.size := by
  induction h with
  | cons_head h t => simp [size]; omega
  | cons_tail h t => simp [size]; omega
  | pair_fst a b => simp [size]; omega
  | pair_snd a b => simp [size]; omega
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem subterm_wf {α : Type u} : WellFounded (@Subterm α) :=
  Subrelation.wf (fun h => size_lt h) (InvImage.wf (@size α) Nat.lt_wfRel.wf)

end Term

open Term

/-- A main term plus a list of auxiliary terms. -/
structure Arguments (α : Type u) where
  main : Term α
  aux : List (Term α)

/-- A definition body: return a result, or call a named definition. -/
inductive Body (Name : Type) (α : Type u) (ρ : Type u) where
  | ret (v : ρ)
  | call (f : Name) (args : Arguments α)

/-- A residual program: one body per definition name. -/
structure Program (Name : Type) (α : Type u) (ρ : Type u) where
  body : Name → Arguments α → Body Name α ρ

/-- A call site for the operational and denotational semantics. -/
structure Call (P : Program Name α ρ) where
  defn : Name
  args : Arguments α

/-- A call site for the call graph. -/
structure CallSite (P : Program Name α ρ) where
  defn : Name
  args : Arguments α

/-- A residual call edge: a call site invokes a definition with arguments. -/
structure CallEdge (P : Program Name α ρ) where
  site : CallSite P
  callee : Name
  args : Arguments α
  body_eq : P.body site.defn site.args = .call callee args

/-- Fixed-arity two-component lexicographic order on `Nat × Nat`. -/
inductive Lex2 : Nat × Nat → Nat × Nat → Prop
  | left {a1 a2 b1 b2 : Nat} (h : a1 < b1) : Lex2 (a1, a2) (b1, b2)
  | right {a1 a2 b2 : Nat} (h : a2 < b2) : Lex2 (a1, a2) (a1, b2)

theorem lex2_acc (p : Nat × Nat) : Acc Lex2 p := by
  obtain ⟨a, b⟩ := p
  revert b
  refine Nat.strongRecOn a ?_
  intro a ih b
  refine Nat.strongRecOn b ?_
  intro b ih2
  constructor
  intro q hq
  obtain ⟨c, d⟩ := q
  cases hq with
  | left h => exact ih c h d
  | right h => exact ih2 d h

theorem lex2_wf : WellFounded Lex2 := ⟨lex2_acc⟩

/-- The lexicographic descent certificate for a program. -/
structure Descent (P : Program Name α ρ) where
  measure : Arguments α → Nat × Nat
  decreases : ∀ (f : Name) (args : Arguments α) (g : Name)
      (a : Arguments α), P.body f args = .call g a →
      Lex2 (measure a) (measure args)

/-- Denotation of a call site by well-founded recursion on the lex measure. -/
noncomputable def denote (P : Program Name α ρ) (d : Descent P) (c : Call P) : ρ :=
  WellFounded.fix (InvImage.wf (fun c : Call P => d.measure c.args) lex2_wf)
    (fun c rec =>
      match h : P.body c.defn c.args with
      | .ret v => v
      | .call g a => rec ⟨g, a⟩ (d.decreases c.defn c.args g a h))
    c

theorem denote_ret {P : Program Name α ρ} {d : Descent P} {c : Call P} {v : ρ}
    (h : P.body c.defn c.args = .ret v) : denote P d c = v := by
  unfold denote
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem denote_call {P : Program Name α ρ} {d : Descent P} {c : Call P}
    {g : Name} {a : Arguments α}
    (h : P.body c.defn c.args = .call g a) :
    denote P d c = denote P d ⟨g, a⟩ := by
  unfold denote
  rw [WellFounded.fix_eq]
  split
  · simp_all
  · rename_i g' a' heq
    have hg : g' = g := by simp_all
    have ha : a' = a := by simp_all
    subst hg
    subst ha
    rfl

/-- The certificate that a call unfolds to its body. -/
structure Unfolds (P : Program Name α ρ) (c : Call P) where
  body : Body Name α ρ
  body_eq : P.body c.defn c.args = body

theorem unfolds_denote {P : Program Name α ρ} {d : Descent P} {c : Call P}
    (u : Unfolds P c) :
    denote P d c = match u.body with
      | .ret v => v
      | .call g a => denote P d ⟨g, a⟩ := by
  cases u with
  | mk body h =>
      cases body with
      | ret v => exact denote_ret h
      | call g a => exact denote_call h

/-- Small-step states: a running call with its ancestor stack, or a return. -/
inductive State (P : Program Name α ρ) where
  | call (c : Call P) (ancestors : List (Call P))
  | ret (v : ρ)

/-- The call/return step relation. A return ends the (tail) call; a call pushes
the current call site on the ancestor stack. -/
inductive Step (P : Program Name α ρ) : State P → State P → Prop
  | ret {c : Call P} {st : List (Call P)} {v : ρ}
      (h : P.body c.defn c.args = .ret v) : Step P (.call c st) (.ret v)
  | call {c : Call P} {st : List (Call P)} {g : Name} {a : Arguments α}
      (h : P.body c.defn c.args = .call g a) :
      Step P (.call c st) (.call ⟨g, a⟩ (c :: st))

/-- The reflexive-transitive closure of `Step`. -/
inductive Star (P : Program Name α ρ) : State P → State P → Prop
  | refl {s : State P} : Star P s s
  | step {s s' t : State P} : Step P s s' → Star P s' t → Star P s t

/-- Fuel-indexed evaluation; the operational reading, not the definition of the
protocol's meaning. -/
def eval (P : Program Name α ρ) : Nat → Call P → Option ρ
  | 0, _ => none
  | n + 1, c =>
      match P.body c.defn c.args with
      | .ret v => some v
      | .call g a => eval P n ⟨g, a⟩

theorem eval_sound {P : Program Name α ρ} (d : Descent P) :
    ∀ (n : Nat) (c : Call P) (v : ρ), eval P n c = some v → denote P d c = v := by
  intro n
  induction n with
  | zero =>
      intro c v h
      simp [eval] at h
  | succ n ih =>
      intro c v h
      unfold eval at h
      split at h
      · rename_i v' hv
        simp at h
        subst h
        exact denote_ret hv
      · rename_i g a hb
        exact (denote_call hb).trans (ih ⟨g, a⟩ v h)

/-- A fold to an ancestor: the call target is a definition on the stack, and the
call descends lexicographically from that ancestor. -/
structure Fold (P : Program Name α ρ) (d : Descent P) (st : List (Call P))
    (c : Call P) where
  callee : Name
  args : Arguments α
  body_eq : P.body c.defn c.args = .call callee args
  ancestor : Call P
  isAncestor : ancestor ∈ st
  sameDefn : callee = ancestor.defn
  descends : Lex2 (d.measure args) (d.measure ancestor.args)

/-- A fold certificate: same definition, lex descent, and denotation
agreement between the folded call and its ancestor. -/
structure FoldCert (P : Program Name α ρ) (d : Descent P) (c anc : Call P) where
  sameDefn : c.defn = anc.defn
  descends : Lex2 (d.measure c.args) (d.measure anc.args)
  agree : denote P d c = denote P d anc

/-- The structural measure: main-term size, then auxiliary-list length. -/
def structuralMeasure {α : Type u} (args : Arguments α) : Nat × Nat :=
  (args.main.size, args.aux.length)

theorem subterm_measure {α : Type u} {a b : Arguments α}
    (h : Term.Subterm a.main b.main) :
    Lex2 (structuralMeasure a) (structuralMeasure b) :=
  Lex2.left (Term.size_lt h)

namespace Reverse

variable {α : Type u}

def listTerm : List α → Term α
  | [] => .nil
  | x :: xs => .cons (.atom x) (listTerm xs)

def arg (xs a : List α) : Arguments α := ⟨listTerm xs, [listTerm a]⟩

def program : Program Unit α (Term α) where
  body := fun _ args =>
    match args.main, args.aux with
    | .nil, acc :: _ => .ret acc
    | .cons h t, acc :: rest => .call () ⟨t, .cons h acc :: rest⟩
    | _, _ => .ret .nil

def defName : Unit := ()

def call (xs a : List α) : Call (program (α := α)) := ⟨defName, arg xs a⟩

theorem body_nil (acc : Term α) (rest : List (Term α)) :
    program.body defName ⟨.nil, acc :: rest⟩ = .ret acc := rfl

theorem body_cons (h t acc : Term α) (rest : List (Term α)) :
    program.body defName ⟨.cons h t, acc :: rest⟩ =
      .call () ⟨t, .cons h acc :: rest⟩ := rfl

def descent : Descent (program (α := α)) where
  measure := structuralMeasure
  decreases := by
    intro f args g a h
    obtain ⟨main, aux⟩ := args
    obtain ⟨main', aux'⟩ := a
    cases main with
    | nil => cases aux <;> simp [program] at h
    | atom x => cases aux <;> simp [program] at h
    | pair x y => cases aux <;> simp [program] at h
    | cons head tail =>
        cases aux with
        | nil => simp [program] at h
        | cons acc rest =>
            simp [program] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Lex2.left (Term.size_lt (Term.Subterm.cons_tail head tail))

theorem denote_nil (a : List α) :
    denote program descent (call [] a) = listTerm a :=
  denote_ret (P := program) (d := descent) (c := call [] a) (v := listTerm a) rfl

theorem denote_cons (x : α) (xs a : List α) :
    denote program descent (call (x :: xs) a) =
      denote program descent (call xs (x :: a)) :=
  denote_call (P := program) (d := descent) (c := call (x :: xs) a)
    (g := ()) (a := arg xs (x :: a)) rfl

theorem denote_reverse (xs a : List α) :
    denote program descent (call xs a) = listTerm (revAcc xs a) := by
  induction xs generalizing a with
  | nil => exact denote_nil a
  | cons x xs ih =>
      rw [denote_cons, ih, Transport.Certificate.revAcc_cons]

theorem eval_reverse (xs a : List α) :
    eval program (xs.length + 1) (call xs a) = some (listTerm (revAcc xs a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
      have hb : program.body defName (arg (x :: xs) a) =
          .call () (arg xs (x :: a)) := rfl
      simp only [eval, call, hb]
      exact ih (x :: a)

theorem eval_residual (xs : List α) :
    eval program (xs.length + 1) (call xs []) = some (listTerm xs.reverse) := by
  rw [eval_reverse, revAcc_reverse]

def fold (x : α) (xs a : List α) :
    Fold program descent [call (x :: xs) a] (call (x :: xs) a) where
  callee := ()
  args := arg xs (x :: a)
  body_eq := rfl
  ancestor := call (x :: xs) a
  isAncestor := List.mem_singleton_self _
  sameDefn := rfl
  descends := by
    simpa [descent, structuralMeasure, arg, call, listTerm] using
      (Lex2.left (Term.size_lt (Term.Subterm.cons_tail (.atom x) (listTerm xs))))

theorem fold_cert (x : α) (xs a : List α) :
    FoldCert program descent (call xs (x :: a)) (call (x :: xs) a) := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa [descent, structuralMeasure, arg, call, listTerm] using
      (Lex2.left (Term.size_lt (Term.Subterm.cons_tail (.atom x) (listTerm xs))))
  · rw [denote_reverse, denote_reverse, Transport.Certificate.revAcc_cons]

theorem eval_two : eval program 3 (call [1, 2] ([] : List Nat)) = some (listTerm [2, 1]) := rfl

def edge (x : α) (xs a : List α) : CallEdge (program (α := α)) where
  site := ⟨defName, arg (x :: xs) a⟩
  callee := ()
  args := arg xs (x :: a)
  body_eq := rfl

end Reverse

namespace Countdown

def program : Program Unit Unit Unit where
  body := fun _ args =>
    match args.aux with
    | [] => .ret ()
    | _ :: rest => .call () ⟨args.main, rest⟩

def defName : Unit := ()

def call (main : Term Unit) (aux : List (Term Unit)) : Call program :=
  ⟨defName, ⟨main, aux⟩⟩

def descent : Descent program where
  measure := structuralMeasure
  decreases := by
    intro f args g a h
    obtain ⟨main, aux⟩ := args
    obtain ⟨main', aux'⟩ := a
    cases aux with
    | nil => simp [program] at h
    | cons t rest =>
        simp [program] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Lex2.right (by simp)

theorem denote_empty (main : Term Unit) :
    denote program descent (call main []) = () :=
  denote_ret (P := program) (d := descent) (c := call main []) (v := ()) rfl

theorem denote_step (main : Term Unit) (t : Term Unit) (rest : List (Term Unit)) :
    denote program descent (call main (t :: rest)) =
      denote program descent (call main rest) :=
  denote_call (P := program) (d := descent) (c := call main (t :: rest))
    (g := ()) (a := ⟨main, rest⟩) rfl

theorem denote_two : denote program descent (call .nil [.nil, .nil]) = () := by
  rw [denote_step, denote_step, denote_empty]

theorem lex_left_witness : Lex2 (0, 0) (1, 0) := Lex2.left (by decide)

theorem lex_right_witness : Lex2 (0, 0) (0, 1) := Lex2.right (by decide)

def edge (main : Term Unit) (t : Term Unit) (rest : List (Term Unit)) :
    CallEdge program where
  site := ⟨defName, ⟨main, t :: rest⟩⟩
  callee := ()
  args := ⟨main, rest⟩
  body_eq := rfl

end Countdown

section Witnesses

-- The structural subterm special case strictly decreases `Term.size`.
example : (Term.cons (.atom 1) .nil).size <
    (Term.cons (.atom 2) (Term.cons (.atom 1) .nil)).size :=
  Term.size_lt (Term.Subterm.cons_tail (.atom 2) (Term.cons (.atom 1) .nil))

-- The structural subterm relation is well-founded at a concrete term.
example : Acc (@Term.Subterm Nat) (Term.cons (.atom 1) .nil) :=
  WellFounded.apply (Term.subterm_wf (α := Nat)) _

-- The fixed lex order is accessible at a concrete measure pair.
example : Acc Lex2 ((1 : Nat), 0) := lex2_acc _

-- A main-term structural subterm is the lex-left special case of the measure.
example :
    Lex2 (structuralMeasure (⟨Reverse.listTerm [2], []⟩ : Arguments Nat))
      (structuralMeasure (⟨Reverse.listTerm [1, 2], []⟩ : Arguments Nat)) :=
  subterm_measure (Term.Subterm.cons_tail (.atom 1) (Reverse.listTerm [2]))

-- The reverse body returns its accumulator on `nil`.
example :
    Reverse.program.body Reverse.defName ⟨.nil, .atom 1 :: []⟩ = .ret (.atom 1) :=
  Reverse.body_nil (.atom 1) []

-- The reverse body calls itself on `cons` with the tail and extended accumulator.
example :
    Reverse.program.body Reverse.defName
        ⟨.cons (.atom 1) (Reverse.listTerm [2]), .atom 3 :: []⟩ =
      .call () ⟨Reverse.listTerm [2], .cons (.atom 1) (.atom 3) :: []⟩ :=
  Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) (.atom 3) []

-- A reverse `cons` call unfolds to its body's recursive call.
example (x : Nat) (xs a : List Nat) :
    denote Reverse.program Reverse.descent (Reverse.call (x :: xs) a) =
      denote Reverse.program Reverse.descent (Reverse.call xs (x :: a)) :=
  unfolds_denote (P := Reverse.program) (d := Reverse.descent)
    (c := Reverse.call (x :: xs) a)
    ⟨.call () ⟨Reverse.listTerm xs, [Reverse.listTerm (x :: a)]⟩, rfl⟩

-- The reverse denotation returns the accumulator on `nil`.
example : denote Reverse.program Reverse.descent (Reverse.call [] [1]) =
    Reverse.listTerm [1] :=
  Reverse.denote_nil [1]

-- The reverse denotation calls itself on `cons` with the extended accumulator.
example :
    denote Reverse.program Reverse.descent (Reverse.call [1, 2] ([] : List Nat)) =
      denote Reverse.program Reverse.descent (Reverse.call [2] [1]) :=
  Reverse.denote_cons 1 [2] []

-- The reverse denotation is the accumulator worker.
example :
    denote Reverse.program Reverse.descent (Reverse.call [1, 2] ([] : List Nat)) =
      Reverse.listTerm [2, 1] := by
  rw [Reverse.denote_reverse, Transport.Certificate.revAcc_reverse]
  simp

-- The fuel evaluation of reverse returns the accumulator-worker term.
example :
    eval Reverse.program 3 (Reverse.call [1, 2] ([] : List Nat)) =
      some (Reverse.listTerm [2, 1]) := by
  simpa using Reverse.eval_reverse [1, 2] []

-- At the empty accumulator the residual run returns the source reverse.
example :
    eval Reverse.program 3 (Reverse.call [1, 2] ([] : List Nat)) =
      some (Reverse.listTerm [2, 1]) := by
  simpa using Reverse.eval_residual [1, 2]

-- The reverse recursive call is a certified fold.
example :
    FoldCert Reverse.program Reverse.descent
      (Reverse.call [2] [1]) (Reverse.call [1, 2] ([] : List Nat)) :=
  Reverse.fold_cert 1 [2] []

-- The reverse call site reaches the reverse definition.
example (x : Nat) (xs a : List Nat) :
    (Reverse.edge x xs a).callee = (Reverse.defName : Unit) := rfl

example (x : Nat) (xs a : List Nat) :
    (Reverse.edge x xs a).site.defn = (Reverse.defName : Unit) := rfl

-- The countdown denotation returns `()` on the empty auxiliary list.
example :
    denote Countdown.program Countdown.descent (Countdown.call .nil []) = () :=
  Countdown.denote_empty .nil

-- The countdown denotation calls itself with the auxiliary tail.
example :
    denote Countdown.program Countdown.descent
        (Countdown.call .nil [.nil, .nil]) =
      denote Countdown.program Countdown.descent (Countdown.call .nil [.nil]) :=
  Countdown.denote_step .nil .nil [.nil]

-- The countdown call site reaches the countdown definition.
example (main t : Term Unit) (rest : List (Term Unit)) :
    (Countdown.edge main t rest).callee = (Countdown.defName : Unit) := rfl

example (main t : Term Unit) (rest : List (Term Unit)) :
    (Countdown.edge main t rest).site.defn = (Countdown.defName : Unit) := rfl

end Witnesses

end Transport.ResidualProtocol
