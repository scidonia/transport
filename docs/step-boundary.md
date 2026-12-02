# Head-step boundary

> **Current status: single core.** `HasTypeDep` has been removed; `HasType` is the only typing judgment.  References below to `HasTypeDep`, `rollDep`, or `caseDep` are historical or legacy theorem/inductive names.  See [single-core.md](single-core.md).

`Transport/Mltt/Step.lean` defines the largest same-type head-step relation on
the simple fragment:

```text
beta   (λx. b) a  ->  b[a]
piB    Π x:A. B    ->  Π x:A. B'
lam    λx:A. t     ->  λx:A. t'
app    f u         ->  f' u
```

and proves

```text
Step t t' -> Simple t -> HasType env Γ t A -> HasType env Γ t' A.
```

## Excluded rules

**App-argument reduction**

```text
u -> u'  =>  f u -> f u'
```

is excluded.  The result type of `app f u` is `subst0 u B`, while that of
`f u'` is `subst0 u' B`; a dependent codomain makes them different.  This rule
needs conversion.

**Pi-domain reduction**

```text
A -> A'  =>  Π x:A. B -> Π x:A'. B
```

is excluded, and formally refuted on the worker: `HasType.pi` types `B` under
the old domain `ctxExtend Γ A`.  With no conversion rule, `B` cannot be retyped
under the syntactically different `A'`.  The counterexample uses a dependent
`B = app (var 0) (var 1)` and a stepped domain.

## Non-vacuity

`Orbit.BetaInstance.redexUnderBinder = λx. (λy. y) x` is not changed by the
outermost `beta` contraction, but `Step.lam (Step.beta ...)` reaches
`identityTm`; `step_preserves_hasType` types that reduct.  So the theorem is
not a restatement of `beta_preserves_hasType`.

## Next

Add `appArg` only after a conversion-aware typing judgment or a
"subject reduction up to conversion" statement.  Do not add same-type
subject reduction for `appArg` or `pi`; both are false in the current calculus.

## The appArg/conversion circularity

Adding `appArg`

```text
u -> u'  =>  f u -> f u'
```

to a conversion-aware subject-reduction theorem needs both:

```text
HasTypeConv env Γ u' A'  and  Conv A A'  ->  u' usable at A
Conv (subst0 u B) (subst0 u' B)
```

The second is conversion congruence under substituting an argument into a
fixed type family `B`.  It is discharged by a **beta-preimage** argument:

```text
app (lam (sort 0) B) u   ->beta  subst0 u B
app (lam (sort 0) B) u   ->appArg app (lam (sort 0) B) u'
app (lam (sort 0) B) u'  ->beta  subst0 u' B
```

and `ConvFull` is symmetric/transitive.  No induction on `B` and no π-domain
rule is needed.  This proves `stepConv_subst0` and hence the closed
`stepConv_hasType_conv_closed`.

## Conversion-aware architecture

The next layer separates the design into:

```text
StepConv   = Step + appArg
ConvFull   = equivalence closure of StepConv
HasTypeConv = HasType | conversion | application
```

Subject reduction up to conversion is closed:

```text
stepConv_hasType_conv_closed :
  StepConv t t' -> Simple t -> HasType env Γ t A ->
  ∃ A', HasTypeConv env Γ t' A' ∧ ConvFull A A'
```

The former `hsub` hypothesis is proved as `stepConv_subst0` via the
beta-preimage.  No extra π-domain conversion rule is required.

## Dependent computation order

J is built from `case`; the first dependent computation step is therefore the
**nullary case-iota**:

```text
case I n (roll I c args) C brs  ->  brs[c]
```

For a nullary constructor the result type is syntactically the case type after
the argument rewrite; no conversion is needed.  The general constructor iota
needs branch-telescope application typing; the J/refl instance needs a context
morphism instantiating the `J` telescope; case/scrutinee congruence needs a
list-general motive-substitution conversion.

Order: nullary iota, then the J-refl instance, then conversion-aware case
congruence.  The former `HasTypeDep` carried no separate subject-reduction
claim.


## Resolved: nullary case-iota

`StepConv.caseIota` and `caseIota_preserves_hasType` now cover

```text
case I n (roll I c args) C brs  ->  brs[c]
```

for a constructor with `paramTys = []` and `recArgs = []`.  The branch is
directly the case result; no conversion is involved.  The Eq/`refl` instance is
the non-vacuity witness.  General constructor iota, the J/refl instance, and
case congruence remain open.

## Resolved: J/refl instance

`Transport/Mltt/JIota.lean` instantiates the `J` telescope with
`p := refl (var 5) (var 4)`, proves the `CtxMap`, transports
`J_has_type_proof`, and applies nullary case-iota to type the `d` branch at the
same type.  This is the J/refl computation instance; the raw `jTerm` is not
itself a redex because its scrutinee is a variable.
