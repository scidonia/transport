import Transport.SCTransform
import Transport.ResidualProtocol

/-!
# Concrete 0-, 1-, and 2-level supercompilation examples

Concrete instances on the real residual run of `Reverse.program` on `[1, 2]`:

* a 0-level configuration graph `revStateGraph` with the residual path
  `revPath` from the initial call to the output `.ret (listTerm [2, 1])`;
* a 1-level transformer `driveT` from the residual state graph to the
  call/return configuration graph `revConfGraph`, with its certificate
  `driveCert` on that run;
* a 2-level coherence cell `runCell` between the drive derivation and the
  denotational compute derivation of the same run.

This module contains only examples: no general supercompiler, no higher
categorical model.
-/

namespace Transport.SCExamples

open Transport.SCTransform Transport.ResidualProtocol

noncomputable section

/-- The reverse residual program over `Nat`. -/
abbrev RevProg : Program Unit Nat (Term Nat) := Reverse.program (α := Nat)

/-! ### Level 0: the concrete residual/output instance -/

/-- The 0-cell graph: residual states with the protocol's step relation. -/
def revStateGraph : Graph := ⟨State RevProg, Step RevProg⟩

/-- The initial configuration of the `[1, 2]` run. -/
def s0 : State RevProg := .call (Reverse.call [1, 2] ([] : List Nat)) []

/-- The configuration after the first call step. -/
def s1 : State RevProg :=
  .call (Reverse.call [2] [1]) [Reverse.call [1, 2] ([] : List Nat)]

/-- The configuration after the second call step. -/
def s2 : State RevProg :=
  .call (Reverse.call [] [2, 1]) [Reverse.call [2] [1], Reverse.call [1, 2] ([] : List Nat)]

/-- The output configuration of the run. -/
def s3 : State RevProg := .ret (Reverse.listTerm [2, 1])

/-- The real residual derivation from the initial call to the output. -/
def revPath : Path revStateGraph.Red s0 s3 :=
  Path.cons
    (Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil []))
    (Path.cons
      (Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) []))
      (Path.cons
        (Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) []))
        (Path.nil s3)))

/-- The concrete run has exactly three steps. -/
theorem revRun_length : revPath.length = 3 := rfl

/-- The same run in the protocol's reflexive-transitive closure. -/
theorem revRun_reaches_output :
    Star RevProg s0 (State.ret (Reverse.listTerm [2, 1])) :=
  Star.step (Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil []))
    (Star.step (Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) []))
      (Star.step (Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) []))
        Star.refl))

/-- The kind tag of a residual state: call or return. -/
def stateTag : State RevProg → Bool
  | .call _ _ => false
  | .ret _ => true

/-- The run starts at a call and ends at a return. -/
theorem revRun_endpoints_distinct : stateTag s0 ≠ stateTag s3 := by
  decide

/-- The output term is the denotation of the initial call. -/
theorem revOutput_eq_denote :
    Reverse.listTerm [2, 1] =
      denote RevProg Reverse.descent (Reverse.call [1, 2] ([] : List Nat)) := by
  rw [Reverse.denote_reverse, Transport.Certificate.revAcc_reverse]
  simp

/-- The output term is not the input term. -/
theorem revOutput_ne_input :
    Reverse.listTerm [2, 1] ≠ Reverse.listTerm [1, 2] := by
  decide

/-! ### Level 1: the drive transformer and its certificate -/

/-- Residual call/return configurations. -/
inductive RevConf where
  | call (c : Call RevProg)
  | out (v : Term Nat)

/-- One residual call/return edge, carrying the body equation as evidence. -/
inductive RevConfRed : RevConf → RevConf → Prop where
  | step {c : Call RevProg} {g : Unit} {a : Arguments Nat}
      (h : RevProg.body c.defn c.args = .call g a) :
      RevConfRed (.call c) (.call ⟨g, a⟩)
  | halt {c : Call RevProg} {v : Term Nat}
      (h : RevProg.body c.defn c.args = .ret v) :
      RevConfRed (.call c) (.out v)

/-- The level-1 target graph. -/
def revConfGraph : Graph := ⟨RevConf, RevConfRed⟩

/-- The drive image of a residual state: forget the stack, keep the call or output. -/
def driveRun : State RevProg → RevConf
  | .call c _ => .call c
  | .ret v => .out v

/-- The drive image of one real step. -/
def driveEdge : {a b : State RevProg} → Step RevProg a b →
    RevConfRed (driveRun a) (driveRun b) := by
  intro a b h
  cases h with
  | call h => exact RevConfRed.step h
  | ret h => exact RevConfRed.halt h

/-- The drive path lift. -/
def driveMapPath : {a b : State RevProg} → Path (Step RevProg) a b →
    Path RevConfRed (driveRun a) (driveRun b)
  | _, _, .nil _ => Path.nil _
  | _, _, .cons e p => Path.cons (driveEdge e) (driveMapPath p)

/-- The level-1 transformer on the real residual run. -/
def driveT : Transformer revStateGraph revConfGraph where
  run := driveRun
  mapPath := driveMapPath
  mapPath_nil := by
    intro a
    rfl
  mapPath_append := by
    have aux : ∀ {a b c : State RevProg} (p : Path (Step RevProg) a b)
        (q : Path (Step RevProg) b c),
        driveMapPath (Path.append p q) = Path.append (driveMapPath p) (driveMapPath q) := by
      intro a b c p q
      induction p with
      | nil => rfl
      | cons e p ih =>
          show Path.cons (driveEdge e) (driveMapPath (Path.append p q)) =
            Path.cons (driveEdge e) (Path.append (driveMapPath p) (driveMapPath q))
          rw [ih]
    intro a b c p q
    exact aux p q

/-- The certificate on the real run, in the call/return graph. -/
def driveCert : Path revConfGraph.Red
    (RevConf.call (Reverse.call [1, 2] ([] : List Nat)))
    (RevConf.out (Reverse.listTerm [2, 1])) :=
  driveT.mapPath revPath

/-- The certificate has three edges. -/
theorem driveCert_length : driveCert.length = 3 := rfl

/-- Both certificate endpoints are the images of the real states. -/
theorem driveCert_endpoints :
    driveT.run s0 = RevConf.call (Reverse.call [1, 2] ([] : List Nat)) ∧
    driveT.run s3 = RevConf.out (Reverse.listTerm [2, 1]) :=
  ⟨rfl, rfl⟩

/-- The certificate is non-empty. -/
theorem driveCert_nonempty : driveCert.length ≠ 0 := by
  rw [driveCert_length]
  decide

/-- The kind tag of a call/return configuration. -/
def revConfTag : RevConf → Bool
  | .call _ => false
  | .out _ => true

/-- The two endpoints of the certificate are different kinds of configuration. -/
theorem driveRun_ne : driveT.run s0 ≠ driveT.run s3 := by
  intro h
  have h' : revConfTag (driveRun s0) = revConfTag (driveRun s3) :=
    congrArg revConfTag h
  have h0 : revConfTag (driveRun s0) = false := rfl
  have h3 : revConfTag (driveRun s3) = true := rfl
  rw [h0, h3] at h'
  exact Bool.false_ne_true h'

/-! ### Level 2: the coherence cell between two derivations -/

/-- The four configurations of the real run, as nodes. -/
inductive RunNode where
  | n0 | n1 | n2 | n3

/-- The residual state presented by each node. -/
def runNodeState : RunNode → State RevProg
  | .n0 => s0
  | .n1 => s1
  | .n2 => s2
  | .n3 => s3

/-- The three real steps of the run, presented as a graph relation. -/
inductive RunRed : RunNode → RunNode → Prop where
  | e0 : RunRed .n0 .n1
  | e1 : RunRed .n1 .n2
  | e2 : RunRed .n2 .n3

/-- The presented run subgraph. -/
def runGraph : Graph := ⟨RunNode, RunRed⟩

/-- Every presented edge is a real residual step. -/
theorem runRed_step : ∀ {i j : RunNode}, RunRed i j →
    Step RevProg (runNodeState i) (runNodeState j) := by
  intro i j e
  cases e with
  | e0 =>
      exact Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil [])
  | e1 =>
      exact Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) [])
  | e2 =>
      exact Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) [])

/-- The remaining real run from each node to the output node. -/
def runSuffix : (i : RunNode) → Path runGraph.Red i .n3
  | .n0 => Path.cons RunRed.e0 (Path.cons RunRed.e1 (Path.cons RunRed.e2 (Path.nil RunNode.n3)))
  | .n1 => Path.cons RunRed.e1 (Path.cons RunRed.e2 (Path.nil RunNode.n3))
  | .n2 => Path.cons RunRed.e2 (Path.nil RunNode.n3)
  | .n3 => Path.nil RunNode.n3

/-- The drive derivation's image function on the run graph. -/
def runDriveRun : RunNode → RevConf
  | .n0 => .call (Reverse.call [1, 2] ([] : List Nat))
  | .n1 => .call (Reverse.call [2] [1])
  | .n2 => .call (Reverse.call [] [2, 1])
  | .n3 => .out (Reverse.listTerm [2, 1])

/-- The drive derivation on one presented edge. -/
def runDriveEdge : {i j : RunNode} → RunRed i j →
    RevConfRed (runDriveRun i) (runDriveRun j) := by
  intro i j e
  cases e with
  | e0 =>
      exact RevConfRed.step (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil [])
  | e1 =>
      exact RevConfRed.step (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) [])
  | e2 =>
      exact RevConfRed.halt (Reverse.body_nil (Reverse.listTerm [2, 1]) [])

/-- The drive derivation's path lift on the run graph. -/
def runDriveMapPath : {i j : RunNode} → Path RunRed i j →
    Path RevConfRed (runDriveRun i) (runDriveRun j)
  | _, _, .nil _ => Path.nil _
  | _, _, .cons e p => Path.cons (runDriveEdge e) (runDriveMapPath p)

/-- The drive 1-cell on the run graph. -/
def runDriveT : Transformer runGraph revConfGraph where
  run := runDriveRun
  mapPath := runDriveMapPath
  mapPath_nil := by
    intro a
    rfl
  mapPath_append := by
    have aux : ∀ {i j k : RunNode} (p : Path RunRed i j) (q : Path RunRed j k),
        runDriveMapPath (Path.append p q) =
          Path.append (runDriveMapPath p) (runDriveMapPath q) := by
      intro i j k p q
      induction p with
      | nil => rfl
      | cons e p ih =>
          show Path.cons (runDriveEdge e) (runDriveMapPath (Path.append p q)) =
            Path.cons (runDriveEdge e)
              (Path.append (runDriveMapPath p) (runDriveMapPath q))
          rw [ih]
    intro i j k p q
    exact aux p q

/-- The compute derivation's image function: the residual output at every node. -/
def runComputeRun : RunNode → RevConf := fun _ => .out (Reverse.listTerm [2, 1])

/-- The compute derivation's path lift is empty. -/
def runComputeMapPath : {i j : RunNode} → Path RunRed i j →
    Path RevConfRed (runComputeRun i) (runComputeRun j) :=
  fun {i _} _ => Path.nil (runComputeRun i)

/-- The compute 1-cell on the run graph. -/
def runComputeT : Transformer runGraph revConfGraph where
  run := runComputeRun
  mapPath := runComputeMapPath
  mapPath_nil := by
    intro a
    rfl
  mapPath_append := by
    intro a b c p q
    rfl

/-- The denotation of each node's configuration. -/
def nodeOut : RunNode → Term Nat
  | .n0 => denote RevProg Reverse.descent (Reverse.call [1, 2] ([] : List Nat))
  | .n1 => denote RevProg Reverse.descent (Reverse.call [2] [1])
  | .n2 => denote RevProg Reverse.descent (Reverse.call [] [2, 1])
  | .n3 => Reverse.listTerm [2, 1]

/-- Every configuration of the run denotes the output term. -/
theorem nodeOut_eq_output : ∀ i : RunNode, nodeOut i = Reverse.listTerm [2, 1] := by
  intro i
  cases i with
  | n0 => exact Reverse.denote_reverse [1, 2] []
  | n1 => exact Reverse.denote_reverse [2] [1]
  | n2 => exact Reverse.denote_nil [2, 1]
  | n3 => rfl

/-- The compute derivation is the residual output of each node's configuration. -/
theorem runCompute_is_nodeOut (i : RunNode) :
    runComputeT.run i = RevConf.out (nodeOut i) := by
  rw [nodeOut_eq_output]
  rfl

/-- The coherence cell between the drive and compute derivations. -/
def runCell : Cell runDriveT runComputeT where
  path := fun i => runDriveT.mapPath (runSuffix i)
  natural := by
    intro i j e
    cases e with
    | e0 =>
        exact (Path.append_nil (runDriveMapPath (runSuffix RunNode.n0))).trans (by rfl)
    | e1 =>
        exact (Path.append_nil (runDriveMapPath (runSuffix RunNode.n1))).trans (by rfl)
    | e2 =>
        exact (Path.append_nil (runDriveMapPath (runSuffix RunNode.n2))).trans (by rfl)

/-- The cell's path at the initial node has three edges. -/
theorem runCell_path_length : (runCell.path .n0).length = 3 := rfl

/-- The cell's path at the initial node is the level-1 certificate. -/
theorem runCell_path_eq_driveCert : runCell.path .n0 = driveCert := rfl

/-- The cell's path family is non-empty. -/
theorem runCell_nonempty : (runCell.path .n0).length ≠ 0 := by
  rw [runCell_path_length]
  decide

/-- The two parallel derivations are distinct. -/
theorem runDerivations_ne : runDriveT ≠ runComputeT := by
  intro h
  have hrun : runDriveT.run RunNode.n0 = runComputeT.run RunNode.n0 :=
    congrArg (fun T : Transformer runGraph revConfGraph => T.run RunNode.n0) h
  have htag : revConfTag (runDriveRun RunNode.n0) = revConfTag (runComputeRun RunNode.n0) :=
    congrArg revConfTag hrun
  have h0 : revConfTag (runDriveRun RunNode.n0) = false := rfl
  have h3 : revConfTag (runComputeRun RunNode.n0) = true := rfl
  rw [h0, h3] at htag
  exact Bool.false_ne_true htag

/-- On every presented edge the drive certificate has one edge. -/
theorem runDrive_cert_length {i j : RunNode} (e : RunRed i j) :
    (runDriveT.cert e).length = 1 := rfl

/-- On every presented edge the compute certificate is empty. -/
theorem runCompute_cert_nil {i j : RunNode} (e : RunRed i j) :
    runComputeT.cert e = Path.nil (RevConf.out (Reverse.listTerm [2, 1])) := rfl

end

end Transport.SCExamples
