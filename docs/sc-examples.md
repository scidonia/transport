# Concrete 0-, 1-, and 2-level supercompilation examples

`Transport/SCExamples.lean` instantiates the certificate 2-category of
[sc-transformers.md](sc-transformers.md) and the residual calling protocol of
[residual-protocol.md](residual-protocol.md) on one real run: the reverse
residual program over `Nat` applied to the list `[1, 2]`. The module gives
three concrete instances of the same run — the residual configuration graph and
its derivation at level 0, a drive transformer and its certificate at level 1,
and a coherence cell between two parallel derivations at level 2. Every
declaration below is checked by the kernel; the module constructs no general
supercompiler and no higher categorical model. Code blocks quote the checked
signatures; where a definition's body is long, the body is summarized in the
surrounding text.

The module imports `Transport.SCTransform` and `Transport.ResidualProtocol` and
lives in the namespace `Transport.SCExamples`. The residual program is the
`Reverse` instance of the protocol instantiated at `Nat`:

```lean
abbrev RevProg : Program Unit Nat (Term Nat) := Reverse.program (α := Nat)
```

A residual state is a running call together with its ancestor stack, or a
return. In this run the four states are these:

```lean
def s0 : State RevProg := .call (Reverse.call [1, 2] ([] : List Nat)) []
def s1 : State RevProg :=
  .call (Reverse.call [2] [1]) [Reverse.call [1, 2] ([] : List Nat)]
def s2 : State RevProg :=
  .call (Reverse.call [] [2, 1]) [Reverse.call [2] [1], Reverse.call [1, 2] ([] : List Nat)]
def s3 : State RevProg := .ret (Reverse.listTerm [2, 1])
```

`Reverse.call xs a` is the call to the single reverse definition with main term
`listTerm xs` and auxiliary list `[listTerm a]`. Thus `s0` starts with the empty
stack, `s1` has the original call on its stack, `s2` has the first callee on top
of the original call, and the return `s3` carries no stack.

The run uses the two definitional body equations of the reverse instance. The
first call step is the `cons` case at atom `1`:

```lean
Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil [])
```

which takes `s0` to `s1` and pushes `Reverse.call [1, 2] []`; the second call
step is the `cons` case at atom `2`:

```lean
Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) [])
```

which takes `s1` to `s2` and pushes `Reverse.call [2] [1]`; and the final step
is the `nil` case of the accumulator:

```lean
Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) [])
```

which takes `s2` to `s3`. The output is tied to the protocol's meaning by

```lean
theorem revOutput_eq_denote :
    Reverse.listTerm [2, 1] =
      denote RevProg Reverse.descent (Reverse.call [1, 2] ([] : List Nat))
```

whose proof rewrites with `Reverse.denote_reverse` and
`Transport.Certificate.revAcc_reverse`. The term produced by the run is
therefore the denotation of the initial call, not merely a chosen endpoint.

## Statement

### Level 0: the residual state graph

The 0-cell is the protocol's state graph on `RevProg`:

```lean
def revStateGraph : Graph := ⟨State RevProg, Step RevProg⟩
```

Its carrier is `State RevProg` and its edge relation is the protocol's
`Step RevProg`. The run is the concrete reduction path

```lean
def revPath : Path revStateGraph.Red s0 s3 :=
  Path.cons
    (Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil []))
    (Path.cons
      (Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) []))
      (Path.cons
        (Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) []))
        (Path.nil s3)))
```

The three edges match the three steps above, and the endpoints are the initial
call and the output return. The checked facts about this path are:

```lean
theorem revRun_length : revPath.length = 3

theorem revRun_reaches_output :
    Star RevProg s0 (State.ret (Reverse.listTerm [2, 1]))

def stateTag : State RevProg → Bool
  | .call _ _ => false
  | .ret _ => true

theorem revRun_endpoints_distinct : stateTag s0 ≠ stateTag s3

theorem revOutput_ne_input :
    Reverse.listTerm [2, 1] ≠ Reverse.listTerm [1, 2]
```

None of these is vacuous. `revRun_length` is `3`, so `revPath` is not the empty
path; `revRun_reaches_output` composes the same three steps in the protocol's
reflexive-transitive closure `Star`, so the return is reachable from `s0` rather
than designated as an endpoint by definition. `stateTag` is `false` on every
`.call` and `true` on every `.ret`, and `revRun_endpoints_distinct` is decided
at the two tags, so the run starts and ends in different kinds of state.
`revOutput_ne_input` is decided on the two distinct list terms, so the run
changes the input term instead of returning it.

### Level 1: the drive transformer and its certificate

The level-1 target graph keeps only the call or output of each state and forgets
the ancestor stack. Its configurations and edges are

```lean
inductive RevConf where
  | call (c : Call RevProg)
  | out (v : Term Nat)

inductive RevConfRed : RevConf → RevConf → Prop where
  | step {c : Call RevProg} {g : Unit} {a : Arguments Nat}
      (h : RevProg.body c.defn c.args = .call g a) :
      RevConfRed (.call c) (.call ⟨g, a⟩)
  | halt {c : Call RevProg} {v : Term Nat}
      (h : RevProg.body c.defn c.args = .ret v) :
      RevConfRed (.call c) (.out v)

def revConfGraph : Graph := ⟨RevConf, RevConfRed⟩
```

Each edge carries the body equation that justifies it, so a call/return edge in
`revConfGraph` is never asserted without a definitional unfolding of the
residual program. The drive transformer is

```lean
def driveT : Transformer revStateGraph revConfGraph
```

with `run := driveRun`, where

```lean
def driveRun : State RevProg → RevConf
  | .call c _ => .call c
  | .ret v => .out v
```

and `mapPath := driveMapPath`, which lifts the empty path to the empty path and
a consed step to the consed lifted edge:

```lean
def driveEdge : {a b : State RevProg} → Step RevProg a b →
    RevConfRed (driveRun a) (driveRun b)

def driveMapPath : {a b : State RevProg} → Path (Step RevProg) a b →
    Path RevConfRed (driveRun a) (driveRun b)
```

`driveEdge` sends `Step.call h` to `RevConfRed.step h` and `Step.ret h` to
`RevConfRed.halt h`, so every real step becomes the matching call/return edge.
The two functor laws are the `Transformer` fields `mapPath_nil` and
`mapPath_append`; the nil law holds by `rfl`, and the append law is proved by
induction on the first path.

The certificate on the run is the lifted path

```lean
def driveCert : Path revConfGraph.Red
    (RevConf.call (Reverse.call [1, 2] ([] : List Nat)))
    (RevConf.out (Reverse.listTerm [2, 1])) :=
  driveT.mapPath revPath
```

and the checked facts are

```lean
theorem driveCert_length : driveCert.length = 3

theorem driveCert_endpoints :
    driveT.run s0 = RevConf.call (Reverse.call [1, 2] ([] : List Nat)) ∧
    driveT.run s3 = RevConf.out (Reverse.listTerm [2, 1])

theorem driveCert_nonempty : driveCert.length ≠ 0

def revConfTag : RevConf → Bool
  | .call _ => false
  | .out _ => true

theorem driveRun_ne : driveT.run s0 ≠ driveT.run s3
```

The certificate has three edges, its endpoints are the images of `s0` and `s3`
(both by `rfl`), and it is non-empty. `revConfTag` separates the two images:
`driveRun_ne` derives a contradiction from `Bool.false_ne_true` after applying
the tag to a hypothetical equality of the two configurations. The images are
therefore genuinely different, not two names for one configuration.

`driveEdge` and the level-2 `runDriveEdge` are `def`s whose type is the
proposition `RevConfRed _ _` rather than `theorem`s. The `def` form is kept
because the proof term appears inside path values: `runCell_path_eq_driveCert`
identifies `runCell.path .n0` with `driveCert`, and the two paths contain these
edge proofs syntactically, so the identity is definitional (`rfl`) rather than a
proof-irrelevance argument. The certificate-shape identities
`driveCert_length`, `runCell_path_length`, `runDrive_cert_length`, and
`runCompute_cert_nil` close by `rfl`, and `driveCert_endpoints` is the pair of
its two `rfl` component proofs. The build
reports only the two advisory `linter.defProp` notes on these declarations.

### Level 2: the coherence cell

The level-2 source graph presents the four configurations of the real run as
four nodes and its three steps as three edges:

```lean
inductive RunNode where
  | n0
  | n1
  | n2
  | n3

def runNodeState : RunNode → State RevProg
  | .n0 => s0
  | .n1 => s1
  | .n2 => s2
  | .n3 => s3

inductive RunRed : RunNode → RunNode → Prop where
  | e0 : RunRed .n0 .n1
  | e1 : RunRed .n1 .n2
  | e2 : RunRed .n2 .n3

def runGraph : Graph := ⟨RunNode, RunRed⟩
```

This is a presented subgraph of the real run, not the full `Step RevProg`
relation. The presentation is honest because every edge is inhabited and each
one is a real step:

```lean
theorem runRed_step : ∀ {i j : RunNode}, RunRed i j →
    Step RevProg (runNodeState i) (runNodeState j)
```

is proved by cases on the edge, returning the same `Step.call` and `Step.ret`
terms used in `revPath`. The remaining real run from each node is recorded by

```lean
def runSuffix : (i : RunNode) → Path runGraph.Red i .n3
```

with three edges from `n0`, two from `n1`, one from `n2`, and the empty path
from `n3`.

Two parallel derivations from `runGraph` to `revConfGraph` are constructed. The
drive derivation follows the run step by step:

```lean
def runDriveT : Transformer runGraph revConfGraph
```

with `run := runDriveRun` sending the four nodes to
`.call (Reverse.call [1, 2] [])`, `.call (Reverse.call [2] [1])`,
`.call (Reverse.call [] [2, 1])`, and `.out (Reverse.listTerm [2, 1])`, and
with each edge lifted by the matching `RevConfRed.step` or `RevConfRed.halt`
carrying the same body equation. On every presented edge its certificate is
exactly one edge:

```lean
theorem runDrive_cert_length {i j : RunNode} (e : RunRed i j) :
    (runDriveT.cert e).length = 1
```

The compute derivation is denotational: it sends every node to the final output
and every edge to the empty path.

```lean
def runComputeT : Transformer runGraph revConfGraph
```

has `run := runComputeRun`, the constant function `fun _ => .out
(Reverse.listTerm [2, 1])`, and `mapPath := runComputeMapPath`, the constant
empty-path lift; both functor laws hold by `rfl`. On every presented edge its
certificate is empty:

```lean
theorem runCompute_cert_nil {i j : RunNode} (e : RunRed i j) :
    runComputeT.cert e = Path.nil (RevConf.out (Reverse.listTerm [2, 1]))
```

The compute derivation is justified by the denotation of each configuration.
The function

```lean
def nodeOut : RunNode → Term Nat
  | .n0 => denote RevProg Reverse.descent (Reverse.call [1, 2] ([] : List Nat))
  | .n1 => denote RevProg Reverse.descent (Reverse.call [2] [1])
  | .n2 => denote RevProg Reverse.descent (Reverse.call [] [2, 1])
  | .n3 => Reverse.listTerm [2, 1]
```

assigns the denotation to the three call states and the output term itself to
the return state. Then

```lean
theorem nodeOut_eq_output : ∀ i : RunNode, nodeOut i = Reverse.listTerm [2, 1]

theorem runCompute_is_nodeOut (i : RunNode) :
    runComputeT.run i = RevConf.out (nodeOut i)
```

The first is proved node by node with `Reverse.denote_reverse` at `n0` and
`n1`, `Reverse.denote_nil` at `n2`, and `rfl` at `n3`; the second rewrites with
the first. So the constant output assigned by the compute derivation is the
denotation of every configuration on the run, not an arbitrary term.

The coherence cell is

```lean
def runCell : Cell runDriveT runComputeT
```

with `path i := runDriveT.mapPath (runSuffix i)`, the drive image of the
remaining real run from each node. Its naturality field has one square per
presented edge:

- the square at `e0 : RunRed .n0 .n1` compares `Path.append (runCell.path .n0)
  (runComputeT.cert e0)` with `Path.append (runDriveT.cert e0)
  (runCell.path .n1)`;
- the square at `e1 : RunRed .n1 .n2` does the same for the second edge;
- the square at `e2 : RunRed .n2 .n3` does the same for the third edge.

Each is closed by `(Path.append_nil …).trans (by rfl)`. `Path.append_nil`
removes the empty compute certificate from the left side, and the remaining
drive prefix concatenated with the suffix lift is definitionally the full
suffix lift, because `runSuffix i` is `Path.cons` of that prefix with
`runSuffix j` and `runDriveMapPath` commutes with that `Path.cons`
definitionally.

The checked facts about the cell are

```lean
theorem runCell_path_length : (runCell.path .n0).length = 3

theorem runCell_path_eq_driveCert : runCell.path .n0 = driveCert

theorem runCell_nonempty : (runCell.path .n0).length ≠ 0

theorem runDerivations_ne : runDriveT ≠ runComputeT
```

The cell's component at the initial node has three edges and is definitionally
the level-1 certificate, so the 2-cell is tied to the earlier construction
rather than independent of it. `runDerivations_ne` separates the two 1-cells by
their images at `n0`: a call tagged `false` against an output tagged `true`.
The two derivations are therefore parallel and distinct, and the cell is a
genuine comparison between them.

## Build and trust

The per-module target is the check that covers this module:

```bash
nix develop -c lake build Transport.SCExamples
```

This was observed to exit 0 and report

```text
Build completed successfully (5 jobs).
```

with only the two advisory `linter.defProp` notes on `driveEdge` and
`runDriveEdge`. The bare root build

```bash
nix develop -c lake build
```

also exits 0 and was observed to report `Build completed successfully (74
jobs).`, but it does not compile `Transport/SCExamples.lean`: `Transport.lean`
is unchanged and does not import this module, so the root build only covers the
root module's import closure. The per-module target above is the check for this
page's declarations; the root build is not.

A `#print axioms` census over all 49 declarations of the module was run from a
scratch file outside the repository that imports the module. Every footprint is
a subset of `{propext, Quot.sound}`. There is no `sorryAx`, no
`Classical.choice`, no `Lean.ofReduceBool`, and no project-local axiom in the
census. Grouped by footprint:

- axiom-free, 5: `revOutput_ne_input`, `RunNode`, `RunRed`, `runGraph`,
  `runSuffix`;
- `{propext, Quot.sound}`, 4: `revOutput_eq_denote`, `nodeOut`,
  `nodeOut_eq_output`, `runCompute_is_nodeOut`;
- `{propext}`, the remaining 40 declarations.

A source scan finds no `sorry`, `admit`, `native_decide`, `axiom`, `partial`, or
`Classical` in the module.

## Boundaries and open work

The module contains examples only. It constructs no general supercompiler, no
supercompiler loop, and no extension of the residual protocol beyond the reverse
instance used here. It constructs no 3-cells or 2-transformers, no higher
supercompilation, and no HoTT or ∞-groupoid model; the `Path` inductive remains
a `Type`-valued walk rather than an identity type. The higher layer above this
one, 2-transformers and 3-cells, is [sc-transformers2.md](sc-transformers2.md).

The 2-cell's source is the presented subgraph `runGraph` of this one run, not
the full `Step RevProg` graph. The presentation is justified by `runRed_step`,
which maps each of its three edges to a real step, and by
`runCell_path_eq_driveCert`, which identifies the cell's initial component with
the level-1 certificate. It asserts nothing about steps outside the run.

The sentence in [sc-transformers.md](sc-transformers.md) that concrete
instances on real program outputs are outside that development stands: it
describes the scope of `Transport.SCTransform`, and this page is a separate
module above that layer. This page does not claim that `sc-transformers.md` was
updated.

At this module's acceptance, `Transport.lean` gained
`import Transport.SCExamples`; the root build now covers this module. The
per-module target in the previous section remains the direct check. The π1
localization that consumes these examples is
[sc-localization2.md](sc-localization2.md).

The 1-transformers and the certificate 2-category are
[sc-transformers.md](sc-transformers.md); the residual calling protocol is
[residual-protocol.md](residual-protocol.md); the 0-level quotient layer is
[sc-localization.md](sc-localization.md); the formalization map is
[formalization.md](formalization.md).
