# A 1-truncated CwF/groupoid model of the certificate calculus

The module [`Transport/SCModel.lean`](../Transport/SCModel.lean) interprets the
certificate calculus of [sc-transformers.md](sc-transformers.md) and the π₁
localization of [sc-localization2.md](sc-localization2.md) in a categorical
model: a strict 1-groupoid as base, a category with families over it, and a
functorial reading of paths, transformers, and cells. It imports
`Transport.SCTransform`, `Transport.SCLocalization2`, and
`Transport.ResidualProtocol`, lives in the namespace `Transport.SCModel`, and
every declaration on this page is checked by the kernel.

Three layers are modelled together. The certificate calculus supplies the data:
a `Path` between configurations, a `Transformer` between graphs, and a `Cell`
between parallel transformers. The π₁ localization supplies the base: the
relation-level free groupoid `Zigzag` with its homotopy `Hom`, quotiented to
`Pi1`. The residual protocol supplies a concrete run: the `Reverse` program on
lists, whose three-step call/return path is interpreted and transported along.

The page records the model data, the interpretation, the identity and transport
laws, the concrete instance, and the separation that keeps the model
non-degenerate. It closes with the 1-truncation boundary: no object-theory type
former, no higher cells, no univalence, and not the Mltt object-theory CwF.

## Statement

### The base: a strict 1-groupoid

The base is a strict 1-groupoid: homs are `Type`-valued, composition has an
inverse on each side, and the five groupoid laws are equalities of hom values.

```lean
structure Groupoid (Obj : Type u) where
  Hom : Obj → Obj → Type u
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {a b} (f : Hom a b), comp (inv f) f = id b
  comp_inv : ∀ {a b} (f : Hom a b), comp f (inv f) = id a
```

`pi1Groupoid R` packs the π₁ quotient of a relation by that structure: its homs
are `Pi1 R a b`, and its five laws are the `Pi1` laws of
[sc-localization2.md](sc-localization2.md). This is the same π₁ data as that
page's `TwoGroupoid` instance, repackaged so that a CwF's substitution laws can
be equalities on types rather than propositions.

```lean
def pi1Groupoid {α : Type u} (R : α → α → Prop) : Groupoid α where
  Hom := fun a b => Pi1 R a b
  id := Pi1.id
  comp := Pi1.comp
  inv := Pi1.inv
  id_comp := Pi1.comp_id_left
  comp_id := Pi1.comp_id_right
  assoc := Pi1.comp_assoc
  inv_comp := Pi1.comp_inv_left
  comp_inv := Pi1.comp_inv_right
```

### The type layer: a CwF over the π₁ groupoid

A category with families over a strict groupoid carries types over contexts,
substitution, a term family, comprehension, and the substitution and
comprehension laws.

```lean
structure CwF (Obj : Type u) where
  base : Groupoid Obj
  Ty : Obj → Type u
  subst : ∀ {a b : Obj}, base.Hom a b → Ty b → Ty a
  subst_id : ∀ {a} (A : Ty a), subst (base.id a) A = A
  subst_comp : ∀ {a b c} (s : base.Hom a b) (t : base.Hom b c) (A : Ty c),
    subst (base.comp s t) A = subst s (subst t A)
  Tm : (a : Obj) → Ty a → Type u
  tmSubst : ∀ {a b} (s : base.Hom a b) {A : Ty b}, Tm b A → Tm a (subst s A)
  tmSubst_id : ∀ {a} {A : Ty a} (t : Tm a A), HEq (tmSubst (base.id a) t) t
  tmSubst_comp : ∀ {a b c} (s : base.Hom a b) (t : base.Hom b c) {A : Ty c}
    (u : Tm c A), HEq (tmSubst (base.comp s t) u) (tmSubst s (tmSubst t u))
  ext : (a : Obj) → Ty a → Obj
  p : ∀ {a} (A : Ty a), base.Hom (ext a A) a
  q : ∀ {a} (A : Ty a), Tm (ext a A) (subst (p A) A)
  pair : ∀ {a b} (s : base.Hom a b) {A : Ty b}, Tm a (subst s A) → base.Hom a (ext b A)
  pair_p : ∀ {a b} (s : base.Hom a b) {A : Ty b} (t : Tm a (subst s A)),
    base.comp (pair s t) (p A) = s
  pair_q : ∀ {a b} (s : base.Hom a b) {A : Ty b} (t : Tm a (subst s A)),
    HEq (tmSubst (pair s t) (q A)) t
  pair_uniq : ∀ {a b} {A : Ty b} (u : base.Hom a (ext b A)),
    u = pair (base.comp u (p A))
      (Eq.mp (congrArg (Tm a) (subst_comp u (p A) A).symm) (tmSubst u (q A)))
```

The concrete instance is `cwfOf R : CwF α`, whose types over a context `a` are
the slice objects of the π₁ groupoid:

```lean
def tyOf {α : Type u} (R : α → α → Prop) (a : α) : Type u :=
  Σ b : α, Pi1 R a b

def substTy {α : Type u} {R : α → α → Prop} {a b : α}
    (s : Pi1 R a b) (A : tyOf R b) : tyOf R a :=
  ⟨A.1, Pi1.comp s A.2⟩
```

A type over `a` is a target configuration together with a reaching π₁ class,
and substitution precomposes the witness. The `Σ` here is the metalanguage's
dependent pair, not an object-theory type former.

Comprehension is likewise read off the groupoid: extending a context by a type
moves to the type's target configuration, the projection is the inverse class,
and pairing composes the substitution with the type's witness.

```lean
def extCtx {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) : α := A.1

def proj {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) :
    Pi1 R (extCtx A) a := Pi1.inv A.2

def pairMor {α : Type u} {R : α → α → Prop} {a b : α} (s : Pi1 R a b)
    {A : tyOf R b} : Pi1 R a (extCtx A) := Pi1.comp s A.2
```

`cwfOf R` takes `Ty := tyOf R`, `subst := substTy`, `Tm := fun _ _ => PUnit`,
`ext := extCtx`, `p := proj`, and `pair := pairMor`; the term substitution is
`PUnit`'s unique element, the projection and pairing laws are the two lemmas
below, and the term component of comprehension holds by `Subsingleton.elim`.

```lean
theorem pairMor_p {α : Type u} {R : α → α → Prop} {a b : α} (s : Pi1 R a b)
    {A : tyOf R b} : Pi1.comp (pairMor s (A := A)) (proj A) = s

theorem pairMor_uniq {α : Type u} {R : α → α → Prop} {a b : α} {A : tyOf R b}
    (u : Pi1 R a (extCtx A)) :
    u = pairMor (Pi1.comp u (proj A))
```

`pairMor_p` is the comprehension law `p ∘ pair = s`, and `pairMor_uniq` says a
section of the projection is determined by its composite with it. Both are the
groupoid's inverse and unit laws under reassociation.

### Paths as substitutions and goals as types

A forward reduction path is embedded in the free groupoid's words and then
quotiented to a π₁ class, which serves as a substitution.

```lean
def pathToZig {α : Type u} {R : α → α → Prop} {a b : α} :
    Path R a b → Zigzag R a b
  | .nil _ => .nil _
  | .cons e p => .fwd e (pathToZig p)

def interpPath {α : Type u} {R : α → α → Prop} {a b : α} (p : Path R a b) :
    Pi1 R a b := Quot.mk _ (pathToZig p)

theorem interpPath_append {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Path R a b) (q : Path R b c) :
    interpPath (Path.append p q) = Pi1.comp (interpPath p) (interpPath q)
```

Path interpretation is functorial: `pathToZig_append` is the word-level
statement, and `interpPath_nil` is definitional. A path read as a goal becomes
a type over its source, and comprehension's projection is inverse to the
interpreted path:

```lean
def interpTy {α : Type u} {R : α → α → Prop} {a b : α} (p : Path R a b) :
    tyOf R a := ⟨b, interpPath p⟩

theorem interpTy_proj_comp {α : Type u} {R : α → α → Prop} {a b : α}
    (p : Path R a b) :
    Pi1.comp (proj (interpTy p)) (interpPath p) = Pi1.id b
```

### Transformers as functors between π₁ groupoids

A transformer acts on free-groupoid words by sending each forward edge to the
word of its certificate and each backward edge to the reversal of that word:

```lean
def mapZig {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf} :
    Zigzag G.Red a b → Zigzag H.Red (F.run a) (F.run b)
  | .nil _ => .nil _
  | .fwd e p => Zigzag.append (pathToZig (F.cert e)) (mapZig F p)
  | .bwd e p => Zigzag.append (Zigzag.reverse (pathToZig (F.cert e))) (mapZig F p)
```

`mapZig_respects` carries the homotopy `Hom` through this action, using the
cancellation laws `Hom.append_reverse_self` and `Hom.reverse_append_self`, so
the action descends to the quotient:

```lean
def mapPi {G H : Graph.{u}} (F : Transformer G H) {a b : G.Conf} :
    Pi1 G.Red a b → Pi1 H.Red (F.run a) (F.run b) :=
  Quot.lift (fun p => Quot.mk _ (mapZig F p))
    (fun _ _ h => Quot.sound (mapZig_respects F h))
```

The assignment is functorial: `mapPi_one` and `mapPi_mul` are the unit and
composition laws on the quotient, and `mapPi_id` and `mapPi_comp` are how the
transformer identity and composition read through it. `mapZig_append`,
`mapZig_fwd_nil`, `mapZig_bwd_nil`, `mapZig_id`, `mapZig_pathToZig`,
`mapZig_reverse`, and `mapZig_comp` are the word-level laws those proofs use.

At the graph level, `fundGroupoid G` is the 1-truncated fundamental groupoid:
its 1-cells are `Pi1 G.Red` and its 2-cells are equality of 1-cells. A
`GFunctor` is a functor between such groupoids, and every transformer induces
one.

```lean
structure GFunctor {O₁ O₂ : Type u} (A : TwoGroupoid O₁) (B : TwoGroupoid O₂) where
  obj : O₁ → O₂
  map : ∀ {a b}, A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)

def fundFunctor {G H : Graph.{u}} (F : Transformer G H) :
    GFunctor (fundGroupoid G) (fundGroupoid H) where
  obj := F.run
  map := fun f => mapPi F f
  map_id := fun a => mapPi_one F a
  map_comp := fun f g => mapPi_mul F f g
```

### Cells as natural π₁ classes

A 2-cell is interpreted as the π₁ class of its path family at each source
configuration:

```lean
def cellPi {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G) (a : C.Conf) :
    Pi1 D.Red (F.run a) (G.run a) :=
  Quot.mk _ (pathToZig (β.path a))
```

The naturality square of a cell is preserved, with the transformer action on
the step's certificate word as the whiskering:

```lean
theorem cellPi_natural {C D : Graph.{u}} {F G : Transformer C D} (β : Cell F G)
    {a b : C.Conf} (e : C.Red a b) :
    Pi1.comp (cellPi β a) (mapPi G (Quot.mk _ (Zigzag.fwd e (Zigzag.nil b)))) =
      Pi1.comp (mapPi F (Quot.mk _ (Zigzag.fwd e (Zigzag.nil b)))) (cellPi β b)
```

The two cell compositions and the identity cell are respected by the
interpretation:

```lean
theorem cellPi_id {C D : Graph.{u}} (F : Transformer C D) (a : C.Conf) :
    cellPi (Cell.id F) a = Pi1.id (F.run a)

theorem cellPi_vcomp {C D : Graph.{u}} {F G H : Transformer C D}
    (γ : Cell G H) (β : Cell F G) (a : C.Conf) :
    cellPi (Cell.vcomp γ β) a = Pi1.comp (cellPi β a) (cellPi γ a)

theorem cellPi_hcomp {C D E : Graph.{u}} {F F' : Transformer C D}
    {L L' : Transformer D E} (β : Cell L L') (α : Cell F F') (a : C.Conf) :
    cellPi (Cell.hcomp β α) a = Pi1.comp (cellPi β (F.run a)) (mapPi L' (cellPi α a))
```

These are exactly the claimed 2-cell laws. No interchange law and no bundled
2-functor are asserted.

### What maps to what

| certificate-calculus data | model |
| --- | --- |
| a configuration `a : G.Conf` | a context, an object of the base groupoid |
| a forward `Path p` | a substitution `interpPath p : Pi1 G.Red a b` |
| a path read as a goal | a type `interpTy p : tyOf G.Red a` |
| a `Transformer F` | a functor `fundFunctor F`, with hom-action `mapPi F` |
| `Transformer.id`, `Transformer.comp` | `mapPi_id`, `mapPi_comp` |
| a certificate path `F.cert e` | the class of `pathToZig (F.cert e)` |
| a `Cell β : Cell F G` | a π₁ class `cellPi β a`, natural by `cellPi_natural` |
| `Cell.id`, `Cell.vcomp`, `Cell.hcomp` | `cellPi_id`, `cellPi_vcomp`, `cellPi_hcomp` |
| an identity proof between 1-cells | the `Prop`-valued `Hom`, then equality of `Pi1` classes |
| substitution along a proof | `substTy`, with the transport laws below |

No functor from the transformer 2-category into a single groupoid is claimed.
`Path` is a forward-only walk with no inverse or cancellation
(`Transport/SCTransform.lean:41-46`), and it is not reinterpreted as
invertible. The interpretation assigns each transformer a functor between π₁
groupoids and each cell a π₁ class natural in that action; inversion happens
only on the localized quotient `Pi1`, where a word can be reversed, never on
`Path`. At the graph level this is a functor from the transformer 1-category
into groupoids and functors, together with the listed 2-cell composition laws.

## Identity and transport soundness

Substitution along the identity is the identity on types, and substitution is
functorial in the π₁ class:

```lean
theorem substTy_id {α : Type u} {R : α → α → Prop} {a : α} (A : tyOf R a) :
    substTy (Pi1.id a) A = A

theorem substTy_comp {α : Type u} {R : α → α → Prop} {a b c : α}
    (s : Pi1 R a b) (t : Pi1 R b c) (A : tyOf R c) :
    substTy (Pi1.comp s t) A = substTy s (substTy t A)
```

The same laws are available for any CwF over any strict groupoid, which is
where transport is stated in its general form:

```lean
theorem CwF.transport_refl {Obj : Type u} (M : CwF Obj) {a : Obj} (A : M.Ty a) :
    M.subst (M.base.id a) A = A

theorem CwF.transport_comp {Obj : Type u} (M : CwF Obj) {a b c : Obj}
    (s : M.base.Hom a b) (t : M.base.Hom b c) (A : M.Ty c) :
    M.subst (M.base.comp s t) A = M.subst s (M.subst t A)

theorem CwF.transport_congr {Obj : Type u} (M : CwF Obj) {a b : Obj}
    {s t : M.base.Hom a b} (h : s = t) (A : M.Ty b) :
    M.subst s A = M.subst t A

theorem CwF.transport_inv {Obj : Type u} (M : CwF Obj) {a b : Obj}
    (s : M.base.Hom a b) (A : M.Ty b) :
    M.subst (M.base.inv s) (M.subst s A) = A
```

`transport_refl` and `transport_comp` are the structure's substitution fields;
`transport_congr` rewrites by the equality of proofs; `transport_inv` composes
along a proof and its inverse and uses `inv_comp` and `subst_id`. Read at
`M := cwfOf (Step revProgram)`, these are the transport laws used by the
residual computation below.

## The term layer is a subsingleton

In a groupoid every display map is invertible, so a section of the
comprehension projection is determined by the projection, and the
comprehension law pins the pairing. The generic term former is therefore
subsingleton-valued, and the model carries its content at the 1-cell level:
`Tm := fun _ _ => PUnit` is the term layer of the groupoid comprehension, not a
shortcut around one. `pair_q` and the term-substitution laws hold by
`Subsingleton.elim`, and the pairing's content is its composite with the
projection, which `pairMor_uniq` identifies.

## The concrete residual run

The residual protocol's `Reverse` program on lists supplies a concrete path.
The program accumulates the input in reverse and returns the reversed list, so
the run of `[1, 2]` has three steps: two calls, one per list cell, and a
return.

```lean
abbrev revProgram : Program Unit Nat (Term Nat) := Reverse.program (α := Nat)

abbrev revStart : State revProgram := .call (Reverse.call [1, 2] ([] : List Nat)) []

abbrev revOut : State revProgram := .ret (Reverse.listTerm [2, 1])

def revPath : Path (Step revProgram) revStart revOut :=
  Path.cons
    (Step.call (Reverse.body_cons (.atom 1) (Reverse.listTerm [2]) .nil []))
    (Path.cons
      (Step.call (Reverse.body_cons (.atom 2) .nil (.cons (.atom 1) .nil) []))
      (Path.cons
        (Step.ret (Reverse.body_nil (Reverse.listTerm [2, 1]) []))
        (Path.nil revOut)))
```

Interpreting `revPath` and substituting back along it computes: the type over
`revOut` with the identity witness transports to the type over `revStart` with
the interpreted path as its witness.

```lean
theorem rev_transport_computes :
    substTy (interpPath revPath)
      (⟨revOut, Pi1.id revOut⟩ : tyOf (Step revProgram) revOut) =
    (⟨revOut, interpPath revPath⟩ : tyOf (Step revProgram) revStart)
```

The computation is `Pi1.comp_id_right` after unfolding `substTy`, so the model's
substitution is not merely well-typed on this run: it is the expected value.

## Non-degeneracy

The model is not degenerate on the loop relation `loopR`. `loopPi1Label`
descends the integer label of [sc-localization2.md](sc-localization2.md) to the
quotient, and the one-step and two-step loops at the single object carry
labels `1` and `2`:

```lean
def loopPi1Label {a b : Unit} : Pi1 loopR a b → Int :=
  Quot.lift (fun p => loopLabel p) (fun _ _ h => loopLabel_hom h)

theorem loop_two_cells_distinct :
    (Quot.mk (Hom (R := loopR)) (Zigzag.fwd trivial (Zigzag.nil ())) : Pi1 loopR () ()) ≠
      (Quot.mk (Hom (R := loopR))
        (Zigzag.fwd (a := ()) (b := ()) trivial
          (Zigzag.fwd (a := ()) (b := ()) trivial (Zigzag.nil ()))) :
        Pi1 loopR () ())
```

Two 1-cells in the same hom are separated, so the model's identity type is not
a subsingleton where the base relation admits two distinct loops. Together with
`interpTy_proj_comp` and `rev_transport_computes`, which compute non-trivially,
this rules out a model whose 1-cells are all trivial.

## The 1-truncation boundary

The model's 2-cells are the `Prop`-valued homotopy `Hom` of
`Transport/SCLocalization2.lean:128` and `fundGroupoid`'s equality of 1-cells;
both are propositions, so the identity type is 1-truncated and there is no
3-cell data. `TwoGroupoid`'s `Hom2` field is `Prop`-valued by its declaration
(`Transport/SCLocalization2.lean:341,346`).

The module declares no homotopy of a homotopy, no `Hom`-of-`Hom`, no `Hom3`, no
higher coherence, and no type former of the object theory — no object-language
universes, no `Pi` or `Sigma` type former, and no inductive families: `Ty` and
`Tm` are the specific families this module declares (the `Σ` of `tyOf` is the
metalanguage's dependent pair, not an object-theory type former), and this is
not a term model. No univalence is available, since identity here is
proof-irrelevant and univalence is inconsistent over proof-irrelevant equality
(`Transport/UnivalenceObstruction.lean:69-76`). This is not the Mltt
object-theory CwF or its initiality, and no Cubical or ∞-groupoid model is
constructed.

Beyond those, the 2-cell laws claimed are exactly `cellPi_id`, `cellPi_vcomp`,
and `cellPi_hcomp`. No interchange law, no bundled 2-functor, and no 2-functor
coherence beyond those laws are asserted, and no π₂-or-higher data is built.

## Build and trust

The per-module target is the check that covers this page's declarations:

```bash
nix develop -c lake build Transport.SCModel
```

The root module `Transport.lean` does not import `Transport.SCModel` at this
revision, so a bare `nix develop -c lake build` builds only the root module's
import closure and does not compile this file. The root build is therefore
non-coverage for this page, and the per-module target above is the check that
covers it.

A scan for `sorry`, `admit`, `native_decide`, `Classical.choice`, and a
top-level `axiom` over `Transport/SCModel.lean` finds nothing.

A `#print axioms` census over the module's 55 source-written declarations
reports every footprint as a subset of `{propext, Quot.sound}`. Grouped by
footprint, 17 declarations are axiom-free, 12 use `propext`, 6 use `Quot.sound`,
and 20 use both. There is no `sorryAx`, no `Classical.choice`, and no
`Lean.ofReduceBool` in the output. The allowed footprints are those recorded in
[formalization.md](formalization.md).

The module imports only `Transport.SCTransform`,
`Transport.SCLocalization2`, and `Transport.ResidualProtocol`; it adds no import
of the Cubical files.

The certificate layer is [sc-transformers.md](sc-transformers.md); the π₁
localization is [sc-localization2.md](sc-localization2.md); the residual calling
protocol and its `Reverse` instance are
[residual-protocol.md](residual-protocol.md); the formalisation map is
[formalization.md](formalization.md).
