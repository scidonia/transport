import Transport.Mltt.Dependent

/-!
# The two typing judgments agree

`HasType` and `HasTypeDep` differ only in the relation each constructor's
premises are stated in.  Their `case` rules both type the branch at
`branchPi I c ctor (args.take sig.params.length) C` and conclude at the motive
instantiated with the scrutinee and the reversed index arguments, and their
`roll` rules both instantiate the constructor's result indices with the full
argument list.  The two derivations therefore carry the same premises, and
each constructor of one judgment maps to the constructor of the other with the
same name.

Neither direction needs a well-formed-environment hypothesis or a nullary
constructor comparison: the `case` rules already meet at `branchPi`, and the
`roll` result types are identical after the full-argument instantiation.
-/

namespace Transport.Mltt.Dependent

open Transport.Mltt

/-- Every core derivation is a dependent derivation. -/
theorem hasType_to_HasTypeDep {env : Env} {Γ : Ctx} {t A : Tm} :
    HasType env Γ t A → HasTypeDep env Γ t A := by
  intro h
  induction h with
  | var Γ x A hx =>
      exact HasTypeDep.var Γ x A hx
  | sort Γ i =>
      exact HasTypeDep.sort Γ i
  | pi Γ A B i j hA hB ihA ihB =>
      exact HasTypeDep.pi Γ A B i j ihA ihB
  | lam Γ A t B i hA ht ihA iht =>
      exact HasTypeDep.lam Γ A t B i ihA iht
  | app Γ t u A B ht hu iht ihu =>
      exact HasTypeDep.app Γ t u A B iht ihu
  | ind Γ I sig args hsig hlen hargs ihargs =>
      exact HasTypeDep.ind Γ I sig args hsig hlen ihargs
  | roll Γ I sig c ctor args hsig hctor hlen hparams hctys hrec
      ihparams ihctys ihrec =>
      exact HasTypeDep.rollDep Γ I sig c ctor args hsig hctor hlen
        ihparams ihctys ihrec
  | case Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs hbranch
      ihscrut ihmotive ihbranch =>
      exact HasTypeDep.caseDep Γ I n sig scrut C brs i args hsig hn hlen
        ihscrut ihmotive hbrs ihbranch

/-- Every dependent derivation is a core derivation. -/
theorem HasTypeDep_to_hasType {env : Env} {Γ : Ctx} {t A : Tm} :
    HasTypeDep env Γ t A → HasType env Γ t A := by
  intro h
  induction h with
  | var Γ x A hx =>
      exact HasType.var Γ x A hx
  | sort Γ i =>
      exact HasType.sort Γ i
  | pi Γ A B i j hA hB ihA ihB =>
      exact HasType.pi Γ A B i j ihA ihB
  | lam Γ A t B i hA ht ihA iht =>
      exact HasType.lam Γ A t B i ihA iht
  | app Γ t u A B ht hu iht ihu =>
      exact HasType.app Γ t u A B iht ihu
  | ind Γ I sig args hsig hlen hargs ihargs =>
      exact HasType.ind Γ I sig args hsig hlen ihargs
  | rollDep Γ I sig c ctor args hsig hctor hlen hparams hctys hrec
      ihparams ihctys ihrec =>
      exact HasType.roll Γ I sig c ctor args hsig hctor hlen
        ihparams ihctys ihrec
  | caseDep Γ I n sig scrut C brs i args hsig hn hlen hscrut hmotive hbrs
      hbranch ihscrut ihmotive ihbranch =>
      exact HasType.case Γ I n sig scrut C brs i args hsig hn hlen
        ihscrut ihmotive hbrs ihbranch

end Transport.Mltt.Dependent
