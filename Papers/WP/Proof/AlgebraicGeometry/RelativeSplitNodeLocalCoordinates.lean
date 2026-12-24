import Mathlib.RingTheory.Localization.AtPrime.Basic
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeAffineCoordinates

/-! The actual affine-node local ring at its origin maps to the complete binary model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry

variable (K : Type*) [Field K]

local instance relativeSplitNodeLocalCoordinatesCommRing (K : Type*) [Field K] :
    CommRing (CoordinateRing K) := Ideal.Quotient.commRing (nodeIdeal K)

private abbrev affineNodePrimeCompl : Submonoid (CoordinateRing K) := (nodeOrigin K).asIdeal.primeCompl

/-- Localization of the actual affine node at its actual origin. -/
abbrev SplitNodeOriginLocalRing := Localization.AtPrime (nodeOrigin K).asIdeal

local notation "Q" => SplitNodeOriginLocalRing K
local notation "R" => CoordinateRing K
local notation "N" => SplitNodeFormalRing K

/-- The original affine node's map into its localization at the origin. -/
abbrev affineNodeOriginLocalizationMap : CoordinateRing K →+* SplitNodeOriginLocalRing K :=
  algebraMap (CoordinateRing K) (Localization.AtPrime (nodeOrigin K).asIdeal)

/-- The two original coordinate functions generate the maximal ideal of the actual node localization. -/
theorem affineNodeOriginLocal_maximalIdeal : maximalIdeal Q =
    Ideal.span {affineNodeOriginLocalizationMap K (xClass K), affineNodeOriginLocalizationMap K (yClass K)} := by
  calc
    maximalIdeal Q = (nodeOrigin K).asIdeal.map (affineNodeOriginLocalizationMap K) :=
      (Localization.AtPrime.map_eq_maximalIdeal (I := (nodeOrigin K).asIdeal)).symm
    _ = _ := by
      have h := congrArg (Ideal.map (affineNodeOriginLocalizationMap K)) (affineNodeOrigin_ideal_eq_span K)
      rw [Ideal.map_span] at h
      simpa using h

private theorem affineNodeToFormal_denominator (r : (nodeOrigin K).asIdeal.primeCompl) :
    IsUnit (affineNodeToFormal K r.1) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← splitNodeFormalResidue_kernel, RingHom.mem_ker]
  change ¬ (splitNodeFormalResidue K).comp (affineNodeToFormal K) r.1 = 0
  rw [affineNodeToFormal_residue]
  exact r.2

/-- The localization map to the formal node, using the original polynomial-coordinate homomorphism. -/
def affineNodeOriginLocalToFormal : Q →+* N :=
  IsLocalization.lift (M := affineNodePrimeCompl K) (g := (affineNodeToFormal K).toRingHom)
    (affineNodeToFormal_denominator K)

/-- The original affine coefficient images are preserved by the local-to-formal node map. -/
theorem affineNodeOriginLocalToFormal_coefficient (r : R) :
    affineNodeOriginLocalToFormal K (affineNodeOriginLocalizationMap K r) = affineNodeToFormal K r :=
  IsLocalization.lift_eq (M := affineNodePrimeCompl K) (S := Q) (affineNodeToFormal_denominator K) r

/-- The actual affine-node local map to the completed binary model is local. -/
theorem affineNodeOriginLocalToFormal_isLocalHom : IsLocalHom (affineNodeOriginLocalToFormal K) := by
  apply ((IsLocalRing.local_hom_TFAE _).out 3 1).mp
  rw [affineNodeOriginLocal_maximalIdeal, Ideal.map_span]
  apply Ideal.span_le.mpr
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [← splitNodeFormalResidue_kernel]
  change splitNodeFormalResidue K (affineNodeOriginLocalToFormal K z) = 0
  rcases hz with rfl | rfl
  · rw [affineNodeOriginLocalToFormal_coefficient, (affineNodeToFormal_coordinates K).1]
    exact MvPowerSeries.constantCoeff_X _
  · rw [affineNodeOriginLocalToFormal_coefficient, (affineNodeToFormal_coordinates K).2]
    exact MvPowerSeries.constantCoeff_X _

end WP.AlgebraicGeometry
