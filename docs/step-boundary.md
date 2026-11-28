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
