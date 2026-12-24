import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Choose

noncomputable section

namespace WP.V5.Stage1.CoherentLift

variable {α D E G : Type*} [Group D] [Group E] [Group G]

/-- Choose lifts of the actual free generators, and use the free universal
property to obtain a single coherent homomorphism. -/
theorem exists_lift_of_free (q : E →* G) (hq : Function.Surjective q) (p : D →* G)
    (e : FreeGroup α ≃* D) : ∃ σ : D →* E, q.comp σ = p := by
  classical
  choose A hA using fun i : α => hq (p (e (FreeGroup.of i)))
  have hc : q.comp (FreeGroup.lift A) = p.comp e.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of] using hA i
  refine ⟨(FreeGroup.lift A).comp e.symm.toMonoidHom, ?_⟩
  ext d
  have h := DFunLike.congr_fun hc (e.symm d)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h

end WP.V5.Stage1.CoherentLift
