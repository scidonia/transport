# Head-step boundary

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
fixed type family `B`.  It cannot be derived from the current `Step` closure:
`Step` has no argument-position rule, and `step_subst` substitutes variables
*inside* `u`, not a term into `B`.

So `appArg`, `Conv` congruence under `subst0`, and a conversion-aware typing
judgment must be designed together.  Adding `appArg` alone is circular.

Current committed boundary: head `Step`, `StepStar`, `Conv`, and
`step_subst`/`stepStar_subst`; no `appArg`, no `HasTypeConv` theorem yet.

## Conversion-aware architecture

The next layer separates the design into:

```text
StepConv   = Step + appArg
ConvFull   = equivalence closure of StepConv
HasTypeConv = HasType | conversion | application
```

Subject reduction up to conversion is proved with one explicit hypothesis:

```text
hsub : StepConv u u' ->
  ConvFull (subst0 u B) (subst0 u' B)
```

This is the only remaining obligation for `appArg`; it is not assumed inside
the subject-reduction theorem, and it is not derivable from the current
head-step closure.  Future work is to prove `hsub` (conversion congruence
under substituting an argument into a fixed type family) or redefine
`HasTypeConv` so it is not needed.
