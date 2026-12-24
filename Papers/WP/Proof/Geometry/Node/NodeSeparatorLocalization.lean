import Papers.WP.Proof.Geometry.Node.NodeTotalQuotient
import Papers.WP.Proof.Geometry.Node.NodeBranchLocalizations

/-! The original branch inclusion is an isomorphism after inverting the
actual regular node element s=X+Y. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [CommRing K] [IsDomain K]

theorem separator_multiple (p : BranchProduct K) :
    branchInclusion K (vanishingPair K p.1 p.2) =
      branchInclusion K (xClass K + yClass K) * p := by
  rw [branchInclusion_vanishingPair, map_add, branchInclusion_x, branchInclusion_y]
  apply Prod.ext <;> simp

theorem separatorLocalized_surjective :
    Function.Surjective (localizedInclusion K (xClass K + yClass K)) := by
  apply (IsLocalization.Away.map_surjective_iff
    (Localization.Away (xClass K + yClass K))
    (Localization.Away (branchInclusion K (xClass K + yClass K)))
    (branchInclusion K).toRingHom (xClass K + yClass K)).mpr
  intro p
  refine ⟨vanishingPair K p.1 p.2, 1, ?_⟩
  change branchInclusion K _ = branchInclusion K (xClass K + yClass K) ^ 1 * p
  simpa only [pow_one] using separator_multiple K p

def separatorLocalizationEquiv : Localization.Away (xClass K + yClass K) ≃+*
    Localization.Away (branchInclusion K (xClass K + yClass K)) :=
  RingEquiv.ofBijective (localizedInclusion K (xClass K + yClass K))
    ⟨localizedInclusion_injective K _, separatorLocalized_surjective K⟩

theorem separatorLocalizationEquiv_toRingHom : (separatorLocalizationEquiv K).toRingHom =
    localizedInclusion K (xClass K + yClass K) := rfl

end WP.Geometry.NodeNormalization
