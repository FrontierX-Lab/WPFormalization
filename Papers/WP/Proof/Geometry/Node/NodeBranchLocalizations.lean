import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteAlgebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual maps obtained by localizing the branch inclusion at X and Y
are isomorphisms. These are canonical localization maps, not fresh models.
-/
noncomputable section
namespace WP.Geometry.NodeBranchFinite
open Polynomial NodeAlgebra
open scoped WP.Geometry.NodeBranchFinite

variable (K : Type*) [CommRing K] [IsDomain K]

def localizedInclusion (r : CoordinateRing K) :
    Localization.Away r →+* Localization.Away (branchInclusion K r) :=
  IsLocalization.Away.map (Localization.Away r)
    (Localization.Away (branchInclusion K r)) (branchInclusion K).toRingHom r

theorem localizedInclusion_injective (r : CoordinateRing K) :
    Function.Injective (localizedInclusion K r) := by
  apply (IsLocalization.Away.map_injective_iff
    (Localization.Away (branchInclusion K r)) (branchInclusion K).toRingHom r).mpr
  intro a ha
  have hz : a = 0 := (branchInclusion_injective K) (by simpa using ha)
  exact ⟨0, by simp [hz]⟩

def xMultiple (p : BranchProduct K) : CoordinateRing K :=
  (coordinateEquiv K).symm ⟨(X * p.1, 0), by simp⟩

def yMultiple (p : BranchProduct K) : CoordinateRing K :=
  (coordinateEquiv K).symm ⟨(0, X * p.2), by simp⟩

theorem branchInclusion_xMultiple (p : BranchProduct K) :
    branchInclusion K (xMultiple K p) = branchInclusion K (xClass K) * p := by
  change ((coordinateEquiv K) ((coordinateEquiv K).symm _)).val = _
  rw [AlgEquiv.apply_symm_apply, branchInclusion_x]
  apply Prod.ext <;> simp

theorem branchInclusion_yMultiple (p : BranchProduct K) :
    branchInclusion K (yMultiple K p) = branchInclusion K (yClass K) * p := by
  change ((coordinateEquiv K) ((coordinateEquiv K).symm _)).val = _
  rw [AlgEquiv.apply_symm_apply, branchInclusion_y]
  apply Prod.ext <;> simp

theorem localizedInclusion_x_surjective :
    Function.Surjective (localizedInclusion K (xClass K)) := by
  apply (IsLocalization.Away.map_surjective_iff (Localization.Away (xClass K))
    (Localization.Away (branchInclusion K (xClass K)))
    (branchInclusion K).toRingHom (xClass K)).mpr
  intro p
  refine ⟨xMultiple K p, 1, ?_⟩
  change branchInclusion K (xMultiple K p) = branchInclusion K (xClass K) ^ 1 * p
  simpa only [pow_one] using branchInclusion_xMultiple K p

theorem localizedInclusion_y_surjective :
    Function.Surjective (localizedInclusion K (yClass K)) := by
  apply (IsLocalization.Away.map_surjective_iff (Localization.Away (yClass K))
    (Localization.Away (branchInclusion K (yClass K)))
    (branchInclusion K).toRingHom (yClass K)).mpr
  intro p
  refine ⟨yMultiple K p, 1, ?_⟩
  change branchInclusion K (yMultiple K p) = branchInclusion K (yClass K) ^ 1 * p
  simpa only [pow_one] using branchInclusion_yMultiple K p

def xLocalizationEquiv : Localization.Away (xClass K) ≃+*
    Localization.Away (branchInclusion K (xClass K)) :=
  RingEquiv.ofBijective (localizedInclusion K (xClass K))
    ⟨localizedInclusion_injective K _, localizedInclusion_x_surjective K⟩

def yLocalizationEquiv : Localization.Away (yClass K) ≃+*
    Localization.Away (branchInclusion K (yClass K)) :=
  RingEquiv.ofBijective (localizedInclusion K (yClass K))
    ⟨localizedInclusion_injective K _, localizedInclusion_y_surjective K⟩

theorem localizedInclusion_algebraMap (r a : CoordinateRing K) :
    localizedInclusion K r (algebraMap (CoordinateRing K) (Localization.Away r) a) =
      algebraMap (BranchProduct K) (Localization.Away (branchInclusion K r))
        (branchInclusion K a) := by
  unfold localizedInclusion IsLocalization.Away.map
  exact IsLocalization.map_eq _ _

end WP.Geometry.NodeBranchFinite
