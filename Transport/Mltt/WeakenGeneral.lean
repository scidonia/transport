import Transport.Mltt.HasTypeRenameGeneral
import Transport.Mltt.Weaken

/-!
# General weakening for the indexed typing judgment

Adding an unused context binder preserves typing when the environment carries
the signature invariants that general renaming needs.  The renamer is
`Tm.shiftSub 1 0`, and `Tm.shift` is by definition the renaming at that
substitution.
-/

namespace Transport.Mltt

open Transport.Mltt.Scoped
open Transport.Mltt.Weaken

theorem hasType_weaken_general {env : Env} {Γ : Ctx} {t A B : Tm}
    (hEnv : WellFormedEnv env) (hArity : EnvIndexArity env)
    (hOrder : EnvBranchOrdered env) (h : HasType env Γ t A) :
    HasType env (B :: Γ) (Tm.shift 1 0 t) (Tm.shift 1 0 A) := by
  simpa [Tm.shift] using
    hasType_rename_general (env := env) hEnv hArity hOrder
      (Wk_insert_front B Γ) h

end Transport.Mltt
