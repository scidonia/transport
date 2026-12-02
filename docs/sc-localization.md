# Observation localization for supercompilation

For a carrier `α`, a reduction relation `R : α → α → Prop` and a
supercompilation relation `S : α → α → Prop`, suppose that `R ⊆ S` and that
every `S` edge already lies in the equivalence closure of `R`. Then the two
closures `EqvGen R` and `EqvGen S` relate exactly the same pairs, and every
observation invariant on `R` lifts to a function on both quotients
`Quot (EqvGen R)` and `Quot (EqvGen S)`, with the two lifts agreeing under the
class map induced by the closure equality.

This is the π0/observable-quotient layer: `EqvGen` classes are connected
components of the graph, and the quotient is a set of components, not a
higher-categorical path object. No identity type, dependent transport, or
∞-groupoid model is constructed here, and no full HoTT model of the
supercompiling graph is claimed; the HoTT layer remains `cubical/`. The
π1-level counterpart, which adds certificate paths and a groupoid localization
while keeping this π0 boundary, is [sc-localization2.md](sc-localization2.md).

## Statement

The carrier abstraction is a graph relation `α → α → Prop`, not a graph
structure and not a `Type`-valued relation: edges may be empty, cyclic, or
reflexive, and nothing is assumed well-founded. `Transport.SCLocalization`
defines the equivalence closure with the constructors `refl`, `step`, `symm`
and `trans`:

```lean
inductive EqvGen {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : EqvGen R a a
  | step {a b : α} : R a b → EqvGen R a b
  | symm {a b : α} : EqvGen R a b → EqvGen R b a
  | trans {a b c : α} : EqvGen R a b → EqvGen R b c → EqvGen R a c
```

An observation is invariant when every edge preserves it:

```lean
def Invariant {α : Type u} {β : Type v} (R : α → α → Prop) (obs : α → β) : Prop :=
  ∀ a b, R a b → obs a = obs b
```

The load-bearing closure statement is pointwise:

```lean
theorem eqvGen_eq {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    ∀ a b, EqvGen S a b ↔ EqvGen R a b
```

The relation form, in the shape the roadmap displays, follows from it:

```lean
theorem eqvGen_eq_fun {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    EqvGen S = EqvGen R
```

An invariant on `R` is constant on closure classes, and every `S` edge is an
`R` closure edge, so the same observation is an invariant on `S`:

```lean
theorem factor {α : Type u} {β : Type v} {r : α → α → Prop} {obs : α → β}
    (h : Invariant r obs) :
    ∀ {a b : α}, EqvGen r a b → obs a = obs b

theorem invariant_of_le {α : Type u} {β : Type v} {R S : α → α → Prop} {obs : α → β}
    (hSR : ∀ a b, S a b → EqvGen R a b) (h : Invariant R obs) :
    Invariant S obs
```

The lift through a quotient computes on representatives, and the class map
induced by the hypotheses agrees with the two lifts:

```lean
theorem factor_commutes {α : Type u} {β : Type v} {r : α → α → Prop}
    (obs : α → β) (h : Invariant r obs) (a : α) :
    liftEqvGen obs h (Quot.mk (EqvGen r) a) = obs a

theorem liftEqvGen_agree_quotientMap {α : Type u} {β : Type v}
    {R S : α → α → Prop} {obs : α → β}
    (h : Invariant R obs)
    (hRS : ∀ a b, R a b → S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    ∀ q : Quot (EqvGen R),
      liftEqvGen obs (invariant_of_le hSR h)
        (quotientMapOf (fun a b hab => EqvGen.step (hRS a b hab)) q)
      = liftEqvGen obs h q
```

The hypotheses make the class map a bijection, so the two quotients are the
same set of components rather than merely pointwise related:

```lean
theorem quotientMapOf_inverse {α : Type u} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → EqvGen S a b)
    (hSR : ∀ a b, S a b → EqvGen R a b) :
    (∀ q : Quot (EqvGen R),
      quotientMapOf hSR (quotientMapOf hRS q) = q) ∧
    (∀ q : Quot (EqvGen S),
      quotientMapOf hRS (quotientMapOf hSR q) = q)
```

## Witness

The primary instance uses the four-element carrier `Witness.Node` with
`n0, n1, n2, n3`. The relation `Witness.R` has `n0 → n1`, `n1 → n2` and the
loop `n3 → n3`; `Witness.S` adds the shortcut `n0 → n2` and nothing else. The
observation `Witness.obs` is `true` on `{n0, n1, n2}` and `false` on `n3`.

The enlargement is genuine: `Witness.strict : S .n0 .n2 ∧ ¬ R .n0 .n2` shows
that `S` strictly extends `R`. The shortcut is nevertheless a two-step `R`
path, so the closures coincide at this graph, in pointwise form as
`Witness.eqvGen` and in relation form as
`Witness.eqvGen_fun : EqvGen S = EqvGen R`.

The observation is not constant, as
`Witness.obs_nonconstant : obs .n0 ≠ obs .n3` records, and the invariant is
non-vacuous: `Witness.invariant : Invariant R obs` and
`Witness.invariant_S : Invariant S obs`. Two components survive on each side,
shown by `Witness.disconnected : ¬ EqvGen R .n0 .n3` and
`Witness.S_disconnected : ¬ EqvGen S .n0 .n3`, so the closure equality is not
a collapse to a universal relation. `Witness.factorization` gives both lifts
on representatives.

A corner instance on `Bool` takes `EmptyInstance.R` empty and
`EmptyInstance.S` to be equality. The inclusion `R ⊆ S` is vacuous but
inhabited, every `S` edge is a closure edge, and `S` still strictly extends
`R` (`EmptyInstance.strict`). The equality closure has two classes:
`EmptyInstance.separated : ¬ EqvGen R true false`. The identity observation is
non-constant there, shown by
`EmptyInstance.obs_nonconstant : obs true ≠ obs false`, and
`EmptyInstance.factorization` gives its lift, so the statement survives the
vacuous-invariant regime without collapsing.

## Build and trust

The module is checked in the repository toolchain with

```bash
nix develop -c lake build Transport.SCLocalization
```

which exits 0 and emits no diagnostics. The root closure is checked with

```bash
nix develop -c lake build
```

which also exits 0. The module target is the check that covers this page's
declarations.

A `#print axioms` census over the 44 source-written declarations in
`Transport/SCLocalization.lean` was run from a scratch file outside the
repository that imports the module. Its observed output was:

```text
'Transport.SCLocalization.EqvGen' does not depend on any axioms
'Transport.SCLocalization.Invariant' does not depend on any axioms
'Transport.SCLocalization.eqvGen_refl' does not depend on any axioms
'Transport.SCLocalization.eqvGen_symm' does not depend on any axioms
'Transport.SCLocalization.eqvGen_trans' does not depend on any axioms
'Transport.SCLocalization.eqvGen_of' does not depend on any axioms
'Transport.SCLocalization.eqvGen_mono' does not depend on any axioms
'Transport.SCLocalization.eqvGen_le' does not depend on any axioms
'Transport.SCLocalization.factor' does not depend on any axioms
'Transport.SCLocalization.liftEqvGen' does not depend on any axioms
'Transport.SCLocalization.quotientMapOf' depends on axioms: [Quot.sound]
'Transport.SCLocalization.eqvGen_eq' does not depend on any axioms
'Transport.SCLocalization.eqvGen_eq_fun' depends on axioms: [propext, Quot.sound]
'Transport.SCLocalization.invariant_of_le' does not depend on any axioms
'Transport.SCLocalization.factor_commutes' does not depend on any axioms
'Transport.SCLocalization.quotientMapOf_mk' depends on axioms: [Quot.sound]
'Transport.SCLocalization.quotientMapOf_inverse' depends on axioms: [Quot.sound]
'Transport.SCLocalization.liftEqvGen_agree_quotientMap' depends on axioms: [Quot.sound]
'Transport.SCLocalization.Witness.Node' does not depend on any axioms
'Transport.SCLocalization.Witness.R' depends on axioms: [propext]
'Transport.SCLocalization.Witness.S' depends on axioms: [propext]
'Transport.SCLocalization.Witness.obs' depends on axioms: [propext]
'Transport.SCLocalization.Witness.eqvGen_0_2' depends on axioms: [propext]
'Transport.SCLocalization.Witness.le' depends on axioms: [propext]
'Transport.SCLocalization.Witness.S_edge_in_R' depends on axioms: [propext]
'Transport.SCLocalization.Witness.strict' depends on axioms: [propext]
'Transport.SCLocalization.Witness.eqvGen' depends on axioms: [propext]
'Transport.SCLocalization.Witness.eqvGen_fun' depends on axioms: [propext, Quot.sound]
'Transport.SCLocalization.Witness.invariant' depends on axioms: [propext]
'Transport.SCLocalization.Witness.invariant_S' depends on axioms: [propext]
'Transport.SCLocalization.Witness.obs_nonconstant' depends on axioms: [propext]
'Transport.SCLocalization.Witness.disconnected' depends on axioms: [propext]
'Transport.SCLocalization.Witness.S_disconnected' depends on axioms: [propext]
'Transport.SCLocalization.Witness.factorization' depends on axioms: [propext]
'Transport.SCLocalization.EmptyInstance.R' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.S' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.obs' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.inv' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.le' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.S_edge_in_R' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.strict' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.obs_nonconstant' does not depend on any axioms
'Transport.SCLocalization.EmptyInstance.separated' depends on axioms: [propext]
'Transport.SCLocalization.EmptyInstance.factorization' does not depend on any axioms
```

Every reported footprint is within the repository policy of `propext` and
`Quot.sound` only, as recorded in [formalization.md](formalization.md). The
development context is
[supercompilation-and-transport.md](supercompilation-and-transport.md).
