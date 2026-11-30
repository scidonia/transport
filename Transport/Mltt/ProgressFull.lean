import Transport.Mltt.StepDepConv

/-!
# Progress on the full core

The full core has no typing rule for `fix`, so every closed well-typed term is
built from the eight remaining formers.  A closed term in that fragment is
either a value — a sort, a `Π`-type, a `λ`-abstraction, an inductive family
instance, or a `roll` — or it takes a contextual dependent step.

The function position is handled as in the lambda-calculus fragment: the empty
context has no variable, and `sort`, `pi` and `ind` are typed at a sort while
`roll` is typed at a family instance, so the only value typed at a `Π`-type is
a `λ`-abstraction.  An application whose function is a value therefore
beta-reduces; otherwise `StepDepCtx.appFun` moves the reduction into the
function position.

For `case`, the scrutinee is typed at a family instance.  A value at that
instance is a `roll`: the value constructors `sort`, `pi` and `lam` are typed
at a sort or a `Π`-type, and `ind` is typed at a sort.  The constructor's
result type is the family instance named by its indices, so the case's
scrutinee instance determines the constructor's family and its argument
length.  The `case` rule also types the scrutinee at exactly that instance, so
the case's index list and the constructor's result indices agree.  The branch
list has one entry per constructor, so the constructor index selects a branch
and `StepDep.iota` fires.  A scrutinee that steps is lifted by
`StepDepCtx.caseScrut`.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-- Values of the full core: sorts, `Π`-types, `λ`-abstractions, inductive
family instances, and constructors. -/
inductive ValueFull : Tm → Prop
  | sort (i : Nat) : ValueFull (.sort i)
  | pi (A B : Tm) : ValueFull (.pi A B)
  | lam (A t : Tm) : ValueFull (.lam A t)
  | ind (I : Nat) (args : List Tm) : ValueFull (.ind I args)
  | roll (I c : Nat) (args : List Tm) : ValueFull (.roll I c args)

/-- The full core syntax: every term former except `fix`.  `fix` has no typing
rule, so no closed well-typed term contains it. -/
inductive CoreFrag : Tm → Prop
  | var (x : Nat) : CoreFrag (.var x)
  | sort (i : Nat) : CoreFrag (.sort i)
  | pi (A B : Tm) : CoreFrag (.pi A B)
  | lam (A t : Tm) : CoreFrag (.lam A t)
  | app (f u : Tm) : CoreFrag (.app f u)
  | ind (I : Nat) (args : List Tm) : CoreFrag (.ind I args)
  | roll (I c : Nat) (args : List Tm) : CoreFrag (.roll I c args)
  | case (I n : Nat) (scrut C : Tm) (brs : List Tm) :
      CoreFrag (.case I n scrut C brs)

/-- `HasType` has no `fix` constructor, so a well-typed term is a core term. -/
theorem coreFrag_of_hasType {env : Env} {Γ : Ctx} {t A : Tm}
    (h : HasType env Γ t A) : CoreFrag t := by
  cases h with
  | var Γ x A0 hx => exact CoreFrag.var x
  | sort Γ i => exact CoreFrag.sort i
  | pi Γ A0 B i j hA hB => exact CoreFrag.pi A0 B
  | lam Γ A0 body B i hA hbody => exact CoreFrag.lam A0 body
  | app Γ f u A0 B hfTy huTy => exact CoreFrag.app f u
  | ind Γ I sig args hsig hlen hargs => exact CoreFrag.ind I args
  | roll Γ I sig c ctor args hsig hctor hlen hparams hctys hrec =>
      exact CoreFrag.roll I c args
  | case Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch =>
      exact CoreFrag.case I n scrut C brs

/-- A value at a `Π`-type is a `λ`-abstraction.  `sort` and `ind` are typed at
a sort, `pi` is typed at a sort, and `roll` is typed at a family instance. -/
theorem value_pi_lam_full {env : Env} {Γ : Ctx} {f A B : Tm}
    (hv : ValueFull f) (hf : HasType env Γ f (.pi A B)) :
    ∃ X t, f = .lam X t := by
  cases hv with
  | sort i => cases hf
  | pi X Y => cases hf
  | lam X t => exact ⟨X, t, rfl⟩
  | ind I args => cases hf
  | roll I c args => cases hf

/-- A value at a family instance is a constructor.  `sort`, `pi` and `lam` are
typed at a sort or a `Π`-type, and `ind` is typed at a sort. -/
theorem value_ind_roll {env : Env} {Γ : Ctx} {f : Tm} {I : Nat}
    {args : List Tm} (hv : ValueFull f)
    (hf : HasType env Γ f (.ind I args)) :
    ∃ J c args0, f = .roll J c args0 := by
  cases hv with
  | sort i => cases hf
  | pi X Y => cases hf
  | lam X t => cases hf
  | ind J as => cases hf
  | roll J c args0 => exact ⟨J, c, args0, rfl⟩

/-- Inverting a typing of a constructor term: the type is the family instance
named by the constructor's result indices, the constructor belongs to the
signature, and its argument list has the signature's full length. -/
theorem roll_typing_inv {env : Env} {Γ : Ctx} {I c : Nat} {args : List Tm}
    {A : Tm} (h : HasType env Γ (.roll I c args) A) :
    ∃ (sig : IndSig) (ctor : CtorSig),
      A = .ind I (args.take sig.params.length ++
        ctor.indices.map (substMany args)) ∧
      lookupIndStrict env I = some sig ∧
      lookupCtor sig c = some ctor ∧
      args.length = sig.params.length + ctor.paramTys.length +
        ctor.recArgs.length := by
  cases h with
  | roll _ _ sig _ ctor _ hsig hctor hlen hparams hctys hrec =>
      exact ⟨sig, ctor, rfl, hsig, hctor, hlen⟩

/-- A branch is present when the branch list has one entry per constructor and
the constructor index is in range. -/
theorem branch_of_length {brs : List Tm} {sig : IndSig} {c : Nat}
    (hlen : brs.length = sig.ctors.length) (hc : c < sig.ctors.length) :
    ∃ br, Tm.branch brs c = some br := by
  have hclen : c < brs.length := by omega
  exact ⟨brs[c]'hclen, List.getElem?_eq_getElem hclen⟩

/-- Progress on the full core: a closed, well-typed core term is a value or
takes a contextual dependent step. -/
theorem progress_full {env : Env} {t A : Tm}
    (h : HasType env [] t A) (hf : CoreFrag t) :
    ValueFull t ∨ ∃ t', StepDepCtx env t t' := by
  revert A
  induction t using tm_strong_induction with
  | step t ih =>
    intro A h
    cases h with
    | var Γ x A0 hx => simp [ctxLookup] at hx
    | sort Γ i => exact Or.inl (ValueFull.sort i)
    | pi Γ A0 B i j hA hB => exact Or.inl (ValueFull.pi A0 B)
    | lam Γ A0 body B i hA hbody => exact Or.inl (ValueFull.lam A0 body)
    | app Γ f u A0 B hfTy huTy =>
        have hsize : Tm.size f < Tm.size (.app f u) := by
          simp only [Tm.size]
          omega
        have hcf : CoreFrag f := coreFrag_of_hasType hfTy
        rcases ih f hsize hcf hfTy with hv | ⟨g, hstep⟩
        · obtain ⟨X, body, hflam⟩ := value_pi_lam_full hv hfTy
          refine Or.inr ⟨Tm.subst0 u body, ?_⟩
          rw [hflam]
          exact StepDepCtx.ofStep (StepDep.beta X body u)
        · exact Or.inr ⟨_, StepDepCtx.appFun hstep⟩
    | ind Γ I sig args hsig hlen hargs => exact Or.inl (ValueFull.ind I args)
    | roll Γ I sig c ctor args hsig hctor hlen hparams hctys hrec =>
        exact Or.inl (ValueFull.roll I c args)
    | case Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch =>
        have hsize : Tm.size scrut < Tm.size (.case I n scrut C brs) := by
          simp only [Tm.size]
          omega
        have hcs : CoreFrag scrut := coreFrag_of_hasType hscrut
        rcases ih scrut hsize hcs hscrut with hv | ⟨s', hstep⟩
        · obtain ⟨J, c, args0, hroll⟩ := value_ind_roll hv hscrut
          subst hroll
          obtain ⟨sig', ctor', hA, hsig', hctor', hlen'⟩ :=
            roll_typing_inv hscrut
          have hJI : J = I := by
            injection hA with hIJ _
            exact hIJ.symm
          subst hJI
          have hsigeq : sig' = sig := by
            have hsome := hsig
            rw [hsig'] at hsome
            exact Option.some.inj hsome
          have hbrs' : brs.length = sig'.ctors.length := by
            rw [hsigeq]
            exact hbrs
          have hc : c < sig'.ctors.length := by
            have hc' := hctor'
            change sig'.ctors[c]? = some ctor' at hc'
            exact (List.getElem?_eq_some_iff.mp hc').1
          obtain ⟨br, hbr⟩ := branch_of_length hbrs' hc
          exact Or.inr ⟨_, StepDepCtx.ofStep
            (StepDep.iota _ n c sig' ctor' args0 C brs br hsig' hctor' hlen' hbr)⟩
        · exact Or.inr ⟨_, StepDepCtx.caseScrut hstep⟩

end Transport.Mltt.Dependent
