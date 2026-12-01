# Free-groupoid localization at the π₁ level

`Transport/SCLocalization2.lean` builds a relation-level free groupoid on a
graph relation and its π₁ quotient, beside — not on top of — the strict
transformer/certificate 2-category of [sc-transformers.md](sc-transformers.md).
A word retains forward and backward steps of a relation `R`; a homotopy
relation on parallel words supplies the 2-cells; and the quotient of parallel
words by that homotopy is an ordinary groupoid. A second presentation adds a
supercompilation relation `S`, an inclusion of `R`-words into `S`-words, and a
certificate word for each `S` edge, with the certificate 2-cells identifying an
`S` edge with its expansion.

The two quotients on this page are made from words, not from carrier points.
[sc-localization.md](sc-localization.md) is the π₀ page: it quotients a carrier
by the equivalence closure `EqvGen R`, so its classes are connected components.
Here the quotient is of parallel 1-cells by a homotopy relation, so its classes
are π₁ classes of a free groupoid; the π₀ statement is recovered as a boundary
theorem, not assumed.

The module imports `Transport.SCLocalization`, `Transport.SCTransform`,
`Transport.ResidualProtocol`, and `Transport.SCExamples`, and lives in the
namespace `Transport.SCLocalization2`. Every declaration below is checked by
the kernel. The development constructs no identity type, no dependent
transport, no CwF or ∞-groupoid model, and makes no π₂-or-higher claim.

## Statement

### 1-cells: words with forward and backward steps

A zigzag word over a relation `R : α → α → Prop` is a `Type`-valued family of
forward and backward steps, with the endpoints as indices:

```lean
inductive Zigzag {α : Type u} (R : α → α → Prop) : α → α → Type u where
  | nil (a : α) : Zigzag R a a
  | fwd {a b c : α} (e : R a b) (p : Zigzag R b c) : Zigzag R a c
  | bwd {a b c : α} (e : R b a) (p : Zigzag R b c) : Zigzag R a c
```

The length counts both kinds of step, and concatenation recurses on the first
word:

```lean
def Zigzag.length {α : Type u} {R : α → α → Prop} {a b : α} : Zigzag R a b → Nat

def Zigzag.append {α : Type u} {R : α → α → Prop} {a b c : α} :
    Zigzag R a b → Zigzag R b c → Zigzag R a c
```

Its algebra is the word-level groupoid composition law:

```lean
@[simp] theorem Zigzag.nil_append {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.append (.nil a) p = p

theorem Zigzag.append_nil {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.append p (.nil b) = p

theorem Zigzag.append_assoc {α : Type u} {R : α → α → Prop} {a b c d : α}
    (p : Zigzag R a b) (q : Zigzag R b c) (r : Zigzag R c d) :
    Zigzag.append (Zigzag.append p q) r = Zigzag.append p (Zigzag.append q r)

theorem Zigzag.length_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Zigzag R a b) (q : Zigzag R b c) :
    (Zigzag.append p q).length = p.length + q.length
```

Reversal swaps `fwd` for `bwd` and turns a word around, and it is an
involution that is anti-homomorphic for `append`:

```lean
def Zigzag.reverse {α : Type u} {R : α → α → Prop} {a b : α} :
    Zigzag R a b → Zigzag R b a

theorem Zigzag.reverse_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Zigzag R a b) (q : Zigzag R b c) :
    Zigzag.reverse (Zigzag.append p q) =
      Zigzag.append (Zigzag.reverse q) (Zigzag.reverse p)

theorem Zigzag.reverse_reverse {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Zigzag.reverse (Zigzag.reverse p) = p
```

`Zigzag` is a new word type beside H2's `Path`. `Path` is the forward-only walk
with constructors `nil` and `cons`
(`Transport/SCTransform.lean:41-46`); it has no `bwd` step and is not
reinterpreted as a groupoid here.

### 2-cells: the free-groupoid homotopy

`Hom` is a `Prop`-valued relation on parallel words. Its generators are adjacent
cancellation of a forward step against the matching backward step, congruence,
and the equivalence-relation closure:

```lean
inductive Hom {α : Type u} {R : α → α → Prop} : {a b : α} →
    Zigzag R a b → Zigzag R a b → Prop where
  | refl {a b : α} (p : Zigzag R a b) : Hom p p
  | symm {a b : α} {p q : Zigzag R a b} : Hom p q → Hom q p
  | trans {a b : α} {p q r : Zigzag R a b} : Hom p q → Hom q r → Hom p r
  | cancel_fwd_bwd {a b c : α} (e : R a b) (p : Zigzag R a c) :
      Hom (.fwd e (.bwd e p)) p
  | cancel_bwd_fwd {a b c : α} (e : R b a) (p : Zigzag R a c) :
      Hom (.bwd e (.fwd e p)) p
  | cons_fwd {a b c : α} (e : R a b) {p q : Zigzag R b c} : Hom p q →
      Hom (.fwd e p) (.fwd e q)
  | cons_bwd {a b c : α} (e : R b a) {p q : Zigzag R b c} : Hom p q →
      Hom (.bwd e p) (.bwd e q)
  | append_right {a b c : α} {p q : Zigzag R a b} (r : Zigzag R b c) : Hom p q →
      Hom (.append p r) (.append q r)
```

Equality of words is a homotopy, and appending a fixed prefix is a congruence
(derived by recursion on that prefix, since `Hom` is closed under appending on
the right as a generator):

```lean
theorem Hom.ofEq {α : Type u} {R : α → α → Prop} {a b : α}
    {p q : Zigzag R a b} (h : p = q) : Hom p q

theorem Hom.append_congr_left {α : Type u} {R : α → α → Prop} {a b c : α}
    (r : Zigzag R a b) {p q : Zigzag R b c} (h : Hom p q) :
    Hom (Zigzag.append r p) (Zigzag.append r q)
```

The homotopy is closed under reversing both ends, and the groupoid inverse laws
are derived, not added as generators:

```lean
theorem Hom.reverse {α : Type u} {R : α → α → Prop} {a b : α}
    {p q : Zigzag R a b} (h : Hom p q) :
    Hom (Zigzag.reverse p) (Zigzag.reverse q)

theorem Hom.append_reverse_self {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) :
    Hom (Zigzag.append p (Zigzag.reverse p)) (.nil a)

theorem Hom.reverse_append_self {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) :
    Hom (Zigzag.append (Zigzag.reverse p) p) (.nil b)
```

### π₁: the quotient groupoid

`Pi1` is the quotient of parallel words by `Hom`. It is a `Type u`, not a
setoid or a bundled category, and composition is a function of classes rather
than of representatives:

```lean
def Pi1 {α : Type u} (R : α → α → Prop) (a b : α) : Type u :=
  Quot (Hom (R := R) : Zigzag R a b → Zigzag R a b → Prop)

def Pi1.comp {α : Type u} {R : α → α → Prop} {a b c : α} :
    Pi1 R a b → Pi1 R b c → Pi1 R a c

def Pi1.id {α : Type u} {R : α → α → Prop} (a : α) : Pi1 R a a

def Pi1.inv {α : Type u} {R : α → α → Prop} {a b : α} :
    Pi1 R a b → Pi1 R b a
```

The five ordinary groupoid laws hold as equalities in `Pi1`:

```lean
theorem Pi1.comp_assoc {α : Type u} {R : α → α → Prop} {a b c d : α}
    (x : Pi1 R a b) (y : Pi1 R b c) (z : Pi1 R c d) :
    Pi1.comp (Pi1.comp x y) z = Pi1.comp x (Pi1.comp y z)

theorem Pi1.comp_id_left {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp (Pi1.id a) x = x

theorem Pi1.comp_id_right {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp x (Pi1.id b) = x

theorem Pi1.comp_inv_left {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp (Pi1.inv x) x = Pi1.id b

theorem Pi1.comp_inv_right {α : Type u} {R : α → α → Prop} {a b : α}
    (x : Pi1 R a b) : Pi1.comp x (Pi1.inv x) = Pi1.id a
```

Composition is defined by nested `Quot.lift`s over `Zigzag.append`.
`comp_id_left` holds by `rfl`; the other laws end in `Quot.sound` plus the path
algebra. No `Classical.choice` occurs anywhere in the module.

### The 2-groupoid presentation

`TwoGroupoid` is the π₁-level presentation. It records 1-cell composition,
identity, and inverse, reflexivity, symmetry, transitivity, and congruence of
`Hom2`, and the weak groupoid laws, all as fields. Because `Hom2` is
`Prop`-valued, any two proofs of the same `Hom2` proposition are equal, so
coherence between 2-cell proofs is automatic:

```lean
structure TwoGroupoid (Obj : Type u) where
  Hom : Obj → Obj → Type u
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  Hom2 : ∀ {a b}, Hom a b → Hom a b → Prop
  Hom2_refl : ∀ {a b} (f : Hom a b), Hom2 f f
  Hom2_symm : ∀ {a b} {f g : Hom a b}, Hom2 f g → Hom2 g f
  Hom2_trans : ∀ {a b} {f g h : Hom a b}, Hom2 f g → Hom2 g h → Hom2 f h
  Hom2_congr : ∀ {a b c} {f f' : Hom a b} {g g' : Hom b c},
    Hom2 f f' → Hom2 g g' → Hom2 (comp f g) (comp f' g')
  id_comp : ∀ {a b} (f : Hom a b), Hom2 (comp (id a) f) f
  comp_id : ∀ {a b} (f : Hom a b), Hom2 (comp f (id b)) f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    Hom2 (comp (comp f g) h) (comp f (comp g h))
  inv_comp : ∀ {a b} (f : Hom a b), Hom2 (comp (inv f) f) (id b)
  comp_inv : ∀ {a b} (f : Hom a b), Hom2 (comp f (inv f)) (id a)
```

A presentation pairs a relation `R` with a supercompilation relation `S`, the
inclusion, and a certificate word for every `S` edge. On `R` edges the
certificate is required to be the singleton word:

```lean
structure Presentation (α : Type u) where
  R : α → α → Prop
  S : α → α → Prop
  hRS : ∀ a b, R a b → S a b
  cert : ∀ a b, S a b → Zigzag R a b
  cert_R : ∀ {a b} (e : R a b), cert a b (hRS a b e) = Zigzag.fwd e (Zigzag.nil b)
```

`inc` relabels every `R` step as the corresponding `S` step; `extend`
replaces every `S` step by its certificate, forward on `fwd` and by the
reversed certificate on `bwd`:

```lean
def Presentation.inc (P : Presentation α) {a b : α} : Zigzag P.R a b → Zigzag P.S a b

def Presentation.extend (P : Presentation α) {a b : α} : Zigzag P.S a b → Zigzag P.R a b
```

The presentation's 2-cells add two certificate generators to `Hom`, and its
π₁ quotient is `Quot (HomP P)`:

```lean
inductive HomP {α : Type u} (P : Presentation α) : {a b : α} →
    Zigzag P.S a b → Zigzag P.S a b → Prop where
  | ofHom {a b : α} {p q : Zigzag P.S a b} : Hom p q → HomP P p q
  | cert {a b : α} (e : P.S a b) :
      HomP P (.fwd e (.nil b)) (P.inc (P.cert a b e))
  | cert_rev {a b : α} (e : P.S a b) :
      HomP P (.bwd e (.nil a)) (Zigzag.reverse (P.inc (P.cert a b e)))
  | symm {a b : α} {p q : Zigzag P.S a b} : HomP P p q → HomP P q p
  | trans {a b : α} {p q r : Zigzag P.S a b} : HomP P p q → HomP P q r → HomP P p r
  | cons_fwd {a b c : α} (e : P.S a b) {p q : Zigzag P.S b c} : HomP P p q →
      HomP P (.fwd e p) (.fwd e q)
  | cons_bwd {a b c : α} (e : P.S b a) {p q : Zigzag P.S b c} : HomP P p q →
      HomP P (.bwd e p) (.bwd e q)
  | append_right {a b c : α} {p q : Zigzag P.S a b} (r : Zigzag P.S b c) : HomP P p q →
      HomP P (.append p r) (.append q r)

def Pi1P {α : Type u} (P : Presentation α) (a b : α) : Type u :=
  Quot (HomP P : Zigzag P.S a b → Zigzag P.S a b → Prop)
```

`Pi1P` carries composition and identity only as the quotient of
`Zigzag.append` and `Zigzag.nil`; it is not the bundled structure. The 2-groupoid
whose 1-cells are `S`-words and whose 2-cells are `HomP` is
`Presentation.twoGroupoid`, a `TwoGroupoid α` whose weak laws are `HomP`
proofs:

```lean
def Presentation.twoGroupoid (P : Presentation α) : TwoGroupoid α
```

Both quotients are quotients by a homotopy on words: `Pi1` by `Hom` on
`R`-words and `Pi1P` by `HomP` on `S`-words. Parallel words that are not
2-cell-connected remain distinct.

### Certificates and their inverses

The two certificate generators are the expansions in the two orientations. The
forward generator is inverted at the same endpoints by symmetry, and the
backward generator records the reversed expansion:

```lean
theorem HomP.cert_inverted {α : Type u} (P : Presentation α) {a b : α} (e : P.S a b) :
    HomP P (P.inc (P.cert a b e)) (Zigzag.fwd e (.nil b))
```

The reversed orientation is not redundant: `P.inc (Zigzag.reverse p)` and
`Zigzag.reverse (P.inc p)` are not definitionally equal, so the inclusion
commutes with reversal only up to `Hom`, as recorded by

```lean
theorem Presentation.inc_reverse {α : Type u} (P : Presentation α) {a b : α}
    (p : Zigzag P.R a b) :
    Hom (P.inc (Zigzag.reverse p)) (Zigzag.reverse (P.inc p))
```

A certificate as a 2-cell of H2's strict layer is inverted in the *opposite*
2-category instead. The source and target graphs are reversed, a transformer is
carried across with its paths reversed, and a cell becomes a cell between the
reversed transformers:

```lean
def GraphOp (G : Transport.SCTransform.Graph.{u}) : Transport.SCTransform.Graph.{u}

def TransformerOp {G H : Transport.SCTransform.Graph.{u}}
    (F : Transport.SCTransform.Transformer G H) :
    Transport.SCTransform.Transformer (GraphOp G) (GraphOp H)

def CellOp {C D : Transport.SCTransform.Graph.{u}}
    {F G : Transport.SCTransform.Transformer C D}
    (β : Transport.SCTransform.Cell F G) :
    Transport.SCTransform.Cell (TransformerOp G) (TransformerOp F)
```

Vertical composition reverses its order under this operation:

```lean
theorem CellOp_vcomp {C D : Transport.SCTransform.Graph.{u}}
    {F G H : Transport.SCTransform.Transformer C D}
    (γ : Transport.SCTransform.Cell G H) (β : Transport.SCTransform.Cell F G) :
    CellOp (Transport.SCTransform.Cell.vcomp γ β) =
      Transport.SCTransform.Cell.vcomp (CellOp β) (CellOp γ)
```

The construction rests on a reversal of `Path`s that changes the relation:

```lean
def pathReverse {α : Type u} {Red : α → α → Prop} {a b : α} :
    Transport.SCTransform.Path Red a b →
      Transport.SCTransform.Path (fun x y => Red y x) b a

theorem pathReverse_append {α : Type u} {Red : α → α → Prop} {a b c : α}
    (p : Path Red a b) (q : Path Red b c) :
    pathReverse (Path.append p q) = Path.append (pathReverse q) (pathReverse p)

theorem pathReverse_reverse {α : Type u} {Red : α → α → Prop} {a b : α}
    (p : Path Red a b) : pathReverse (pathReverse p) = p
```

A same-category `Cell G F` is not expressible from H2's forward-only data. The
naturality square of `β : Cell F G` is an equality of appended paths; reversing
its two sides to construct a `Cell G F` would require cancelling `Path`s. H2's
`Path` is the forward-only inductive with `nil` and `cons`
(`Transport/SCTransform.lean:41-46`) and supplies no inverse or cancellation,
so the reversed square cannot be derived from `β`. `CellOp` supplies the
inversion in the opposite 2-category, where the reversed square is provable
from `pathReverse` and its append algebra. Nothing here reinterprets `Path`,
and no functor from the transformer 2-category into `Pi1P` is claimed.

The strict layer and the presentation therefore meet at the certificate
assignment `cert : S a b → Zigzag R a b`, and concretely at
`runLongPath_real`, H3's `runCell`, and the length identity

```lean
theorem runCellOp_path_length :
    ((CellOp Transport.SCExamples.runCell).path Transport.SCExamples.RunNode.n0).length = 3
```

### The inclusion and its extension

`incPi1` sends an `R`-word class to the class of its image under `inc`;
`extendPi1` sends an `S`-word class to the class of its expansion. Each is a
functor: both preserve identities and composition.

```lean
def incPi1 {α : Type u} (P : Presentation α) {a b : α} :
    Pi1 P.R a b → Pi1P P a b

def extendPi1 {α : Type u} (P : Presentation α) {a b : α} :
    Pi1P P a b → Pi1 P.R a b

theorem incPi1_id {α : Type u} (P : Presentation α) (a : α) :
    incPi1 P (Pi1.id a) = Pi1P.id P a

theorem incPi1_comp {α : Type u} (P : Presentation α) {a b c : α}
    (x : Pi1 P.R a b) (y : Pi1 P.R b c) :
    incPi1 P (Pi1.comp x y) = Pi1P.comp P (incPi1 P x) (incPi1 P y)

theorem extendPi1_id {α : Type u} (P : Presentation α) (a : α) :
    extendPi1 P (Pi1P.id P a) = Pi1.id a

theorem extendPi1_comp {α : Type u} (P : Presentation α) {a b c : α}
    (x : Pi1P P a b) (y : Pi1P P b c) :
    extendPi1 P (Pi1P.comp P x y) =
      Pi1.comp (extendPi1 P x) (extendPi1 P y)
```

They are mutually inverse at π₁. The two round trips are the triangle
identities of the localization:

```lean
theorem extend_inc_pi1 {α : Type u} (P : Presentation α) {a b : α}
    (x : Pi1 P.R a b) : extendPi1 P (incPi1 P x) = x

theorem inc_extend_pi1 {α : Type u} (P : Presentation α) {a b : α}
    (y : Pi1P P a b) : incPi1 P (extendPi1 P y) = y
```

`extend_inc_pi1` rests on the word-level statement that expanding the inclusion
of an `R`-word recovers the word,

```lean
theorem Presentation.extend_inc (P : Presentation α) {a b : α}
    (p : Zigzag P.R a b) : Hom (P.extend (P.inc p)) p
```

and `inc_extend_pi1` rests on the corresponding `HomP` statement
`inc_extend_hom : HomP P (P.inc (P.extend p)) p`. Its `bwd` case consumes
`Presentation.inc_reverse` together with `HomP.cert_rev`; `cert_rev` alone does
not close it. Well-definedness of the two functors requires the congruence
lemmas `inc_of_hom` (on `Hom`) and `extend_respects` (on `HomP`), built on the
append laws `Presentation.inc_append` and `Presentation.extend_append`.

### The π₀ boundary retained

The π₁ quotient does not create or destroy connected components. The bridge is
that an inhabited word is exactly a closure edge, and conversely:

```lean
theorem Zigzag.toEqvGen {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Zigzag R a b) : Transport.SCLocalization.EqvGen R a b

theorem eqvGen_to_zigzag {α : Type u} {R : α → α → Prop} {a b : α}
    (h : Transport.SCLocalization.EqvGen R a b) : Nonempty (Zigzag R a b)

theorem zigzag_nonempty_iff_eqvGen {α : Type u} {R : α → α → Prop} {a b : α} :
    Nonempty (Zigzag R a b) ↔ Transport.SCLocalization.EqvGen R a b
```

Every `S` edge is a closure edge of `R` through its certificate, so the
presentation's π₀ components are H1's π₀ components:

```lean
theorem cert_eqvGen {α : Type u} (P : Presentation α) {a b : α} (e : P.S a b) :
    Transport.SCLocalization.EqvGen P.R a b

theorem pi0_boundary {α : Type u} (P : Presentation α) {a b : α} :
    Nonempty (Pi1P P a b) ↔ Transport.SCLocalization.EqvGen P.R a b

theorem pi0_components_agree {α : Type u} (P : Presentation α) {a b : α} :
    Nonempty (Pi1 P.R a b) ↔ Nonempty (Pi1P P a b)
```

`pi0_boundary` is proved through H1's `eqvGen_eq`
(`Transport/SCLocalization.lean:96`), applied with `P.hRS` and `cert_eqvGen`:
the closure of `S` equals the closure of `R` when every `S` edge is already an
`R` closure edge. `pi0_components_agree` composes that theorem with the
non-emptiness bridges of the two quotients. This is a statement about
components; it does not identify the two quotient types, and it says nothing
about parallel words within a component.

### Non-collapse on the real run

The concrete presentation is H3's real reverse-program run. `RunNode` has four
nodes `n0`–`n3`, `RunRed` has the three steps `e0`, `e1`, `e2`, and
`revPath : Path revStateGraph.Red s0 s3` is the three-step real derivation
(`Transport/SCExamples.lean:50,188,199`). The supercompilation relation adds one
compute shortcut from the initial node to the output node:

```lean
inductive RunS : Transport.SCExamples.RunNode → Transport.SCExamples.RunNode → Prop where
  | e0 : RunS .n0 .n1
  | e1 : RunS .n1 .n2
  | e2 : RunS .n2 .n3
  | shortcut : RunS .n0 .n3
```

The certificate is defined by matching on the endpoint *data* — the twelve
impossible pairs are closed by `nomatch` on the `RunS` proof — and it is the
singleton word on each real edge:

```lean
def runS_of : ∀ {a b}, Transport.SCExamples.RunRed a b → RunS a b

def runCert (a b : Transport.SCExamples.RunNode) (h : RunS a b) :
    Zigzag Transport.SCExamples.RunRed a b

theorem runCert_R : ∀ {a b} (e : Transport.SCExamples.RunRed a b),
    runCert a b (runS_of e) = Zigzag.fwd e (Zigzag.nil b)

def runPresentation : Presentation Transport.SCExamples.RunNode
```

On the shortcut, the certificate is the three-step real word, and the
`runRed_step` image of that word is R1's real reverse-run path:

```lean
theorem runLongPath_real :
    Transport.SCExamples.revPath =
      Transport.SCTransform.Path.cons
        (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e0))
        (Transport.SCTransform.Path.cons
          (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e1))
          (Transport.SCTransform.Path.cons
            (Transport.SCExamples.runRed_step (Transport.SCExamples.RunRed.e2))
            (Transport.SCTransform.Path.nil Transport.SCExamples.s3)))
```

This is proved by `rfl`: the certificate word's image is the real derivation,
not a synthetic path chosen to make the presentation work. The two parallel
1-cells are distinct words, with different lengths, and are identified only by
the certificate 2-cell:

```lean
def runShortcutWord :
    Zigzag RunS Transport.SCExamples.RunNode.n0 Transport.SCExamples.RunNode.n3

def runLongWord :
    Zigzag RunS Transport.SCExamples.RunNode.n0 Transport.SCExamples.RunNode.n3

theorem runShortcutWord_length : runShortcutWord.length = 1

theorem runLongWord_length : runLongWord.length = 3

theorem runWords_ne : runShortcutWord ≠ runLongWord

theorem runShortcut_hom : HomP runPresentation runShortcutWord runLongWord

theorem runShortcut_eq_in_pi1 :
    (Quot.mk (HomP runPresentation) runShortcutWord :
      Pi1P runPresentation Transport.SCExamples.RunNode.n0
        Transport.SCExamples.RunNode.n3) = Quot.mk _ runLongWord
```

`runWords_ne` is decided on the two lengths (`1 ≠ 3`), so the shortcut and the
real word are different 1-cells; `runShortcut_hom` is the certificate generator
at the shortcut, and `runShortcut_eq_in_pi1` is its `Quot.sound`. The collapse
from length 1 to length 3 therefore happens at the 2-cell level only.

The enlargement is strict and survives the equivalence: `RunS` has the shortcut
and `RunRed` does not, and both round trips hold at the run's classes.

```lean
theorem runS_strict : RunS .n0 .n3 ∧ ¬ Transport.SCExamples.RunRed .n0 .n3

theorem run_inclusion_roundtrip (x : Pi1 Transport.SCExamples.RunRed .n0 .n3) :
    extendPi1 runPresentation (incPi1 runPresentation x) = x

theorem run_certificate_roundtrip (y : Pi1P runPresentation .n0 .n3) :
    incPi1 runPresentation (extendPi1 runPresentation y) = y

theorem runEqv :
    Transport.SCLocalization.EqvGen Transport.SCExamples.RunRed .n0 .n3

theorem runPi1_components :
    Nonempty (Pi1P runPresentation .n0 .n3) ↔
      Transport.SCLocalization.EqvGen Transport.SCExamples.RunRed .n0 .n3

theorem runPi1_nonempty : Nonempty (Pi1P runPresentation .n0 .n3)
```

`runS_strict` names the shortcut and refutes every `RunRed .n0 .n3`
constructor, so `S` is not `R` renaming. The round trips are the general
triangle identities instantiated at the real endpoints, and `runPi1_nonempty`
is derived from the three real steps through `runEqv`, not assumed.

### Non-totality on one self-loop

A one-object presentation with one loop shows that the quotient does not
identify all parallel 1-cells. The relation is universal on `Unit`, the
certificate is the single generator, and the label counts forward steps and
subtracts backward steps:

```lean
def loopR : Unit → Unit → Prop

abbrev loopS : Unit → Unit → Prop

def loopCert (a b : Unit) (_ : loopS a b) : Zigzag loopR a b

abbrev loopPresentation : Presentation Unit

def loopLabel {a b : Unit} : Zigzag loopR a b → Int
```

The label is additive on `append`, negated by `reverse`, and invariant on both
homotopies, including expansion of a certificate:

```lean
theorem loopLabel_append {a b c : Unit} (p : Zigzag loopR a b) (q : Zigzag loopR b c) :
    loopLabel (Zigzag.append p q) = loopLabel p + loopLabel q

theorem loopLabel_reverse {a b : Unit} (p : Zigzag loopR a b) :
    loopLabel (Zigzag.reverse p) = - loopLabel p

theorem loopLabel_hom {a b : Unit} {p q : Zigzag loopR a b} (h : Hom p q) :
    loopLabel p = loopLabel q

theorem loopLabel_homP {a b : Unit} {p q : Zigzag loopPresentation.S a b}
    (h : HomP loopPresentation p q) : loopLabel p = loopLabel q
```

The label therefore descends to a function on `Pi1P`, and the one-step and
two-step loops at the single object have labels `1` and `2`:

```lean
def loopPi1Label {a b : Unit} : Pi1P loopPresentation a b → Int

theorem loop_not_total :
    (Quot.mk (HomP loopPresentation)
        (Zigzag.fwd (R := loopS) trivial (Zigzag.nil ())) :
      Pi1P loopPresentation () ()) ≠
    Quot.mk (HomP loopPresentation)
      (Zigzag.fwd (R := loopS) (a := ()) (b := ()) trivial
        (Zigzag.fwd (R := loopS) trivial (Zigzag.nil ())))
```

The two `Quot.mk` values are separated by `loopPi1Label` at `1` and `2`, so the
quotient is not the universal relation on parallel words. The middle node of
the two-step word carries explicit `a := ()` and `b := ()` binders because the
`Unit` endpoints do not determine it.

## Build and trust

The per-module target is the check that covers this page's declarations:

```bash
nix develop -c lake build Transport.SCLocalization2
```

This was observed to exit 0 and report

```text
Build completed successfully (7 jobs).
```

with no diagnostic attributed to `Transport/SCLocalization2.lean`; the only
output besides the build line is the advisory `linter.defProp` replay from
`Transport/SCExamples.lean`, which is pre-existing. The root module
`Transport.lean` does not import `Transport.SCLocalization2` at this revision
(it imports `Transport.SCLocalization`), so a bare `lake build` builds only the
root module's import closure and does not compile this file. The root build is
therefore non-coverage for this page, and the per-module target above is the
check that covers it.

A scan for `sorry`, `admit`, `native_decide`, a top-level `axiom`, and
`Classical` over `Transport/SCLocalization2.lean` finds nothing.

A `#print axioms` census over the module's 101 source-written declarations was
run from a scratch file outside the repository that imports the module. Every
footprint is a subset of `{propext, Quot.sound}`; there is no `sorryAx`, no
`Classical.choice`, and no `Lean.ofReduceBool` in the output. Grouped by
footprint:

- axiom-free, 56 declarations, including `Zigzag`, `Zigzag.length`,
  `Hom`, `Hom.ofEq`, `HomP.cert_inverted`, `CellOp`, `pi0_boundary`, `runCert`,
  `runCert_R`, `runWords_ne`, and `runS_strict`;
- `{propext}`, 19 declarations, including `Presentation.twoGroupoid`,
  `runLongPath_real`, and `runCellOp_path_length`;
- `{Quot.sound}`, 5 declarations, including `Pi1.comp`, `CellOp_vcomp`, and
  `runShortcut_eq_in_pi1`;
- `{propext, Quot.sound}`, 21 declarations, including `Pi1.comp_assoc`,
  `incPi1`, `extendPi1`, `extend_inc_pi1`, `inc_extend_pi1`, and
  `loop_not_total`.

Every reported footprint is within the repository policy of `propext` and
`Quot.sound` only, as recorded in [formalization.md](formalization.md).

## Boundaries and open work

The module constructs no identity type and no dependent transport, no CwF or
∞-groupoid model, and makes no π₂-or-higher claim. The quotients are by `Hom`
and `HomP` only: parallel words that are not related by the 2-cell relation stay
distinct, as `runWords_ne` and `loop_not_total` witness at the two concrete
presentations. `TwoGroupoid` is `Prop`-valued in its 2-cells; that truncation is
what makes it a π₁-level presentation rather than a type-valued 2-groupoid.

H2's strict transformer/certificate 2-category is the generating strict layer.
Its `Path` remains a forward-only walk, and a same-category `Cell` inverse is
impossible because `Path` has no cancellation; certificates are inverted in the
opposite 2-category by `TransformerOp`, `CellOp`, and `CellOp_vcomp`. No functor
from the transformer 2-category into `Pi1P` is claimed, and `CellOp` is not
wired into `Pi1P`. The layers meet at the certificate field `cert` and,
concretely, at `runLongPath_real`, H3's `runCell`, and
`runCellOp_path_length`. H2's declarations used here are `Graph` (through
`GraphOp`), `Path` with `Path.append` and `Path.length` (through `pathReverse`,
`CellOp`, and the length identity), `Transformer` (through `TransformerOp`),
`Cell`, `Cell.vcomp`, and `Cell.ext'`. H2's strict coherence (`Coherent`, `Cell.hcomp`)
and its `Witness.W` cycle remain H2's own evidence and are not re-proved here.

The π₀ statement on this page is a boundary theorem about components, not an
identification of quotient types; [sc-localization.md](sc-localization.md) is
the π₀ page and its statement stands. [sc-transformers.md](sc-transformers.md)
scopes its own development, including the sentence that `Path` is not a
groupoid or a π₁ quotient; that scoping remains true here, because this page
adds `Zigzag`/`Hom`/`Pi1` beside `Path` rather than reinterpreting it. This
page links to those pages; they do not yet link back.

The concrete instance is H3's run, documented in
[sc-examples.md](sc-examples.md); the module imports H3 and cites its
`RunNode`, `RunRed`, `runRed_step`, `revPath`, and `runCell` rather than
re-deriving them. The residual calling protocol is
[residual-protocol.md](residual-protocol.md); the formalization map is
[formalization.md](formalization.md).
