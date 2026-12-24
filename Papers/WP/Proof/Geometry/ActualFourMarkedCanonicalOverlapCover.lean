import Papers.WP.Proof.Geometry.Node.OriginalMarkedQuadraticTransitions

/-! The overlap of the two original infinity charts is already in the
original node chart, by the homogeneous conic equation itself. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace
open WP.Geometry.OriginalMarkedCartier
open scoped WP.Geometry.ProjectiveSmoothing

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- On the same original marked conic, both infinity coordinates can
be nonzero only where the original Z coordinate is nonzero. -/
theorem actualFourMarkedInfinityOverlap_le_nodeChart :
    familyChart K 0 ⊓ familyChart K 1 ≤ familyChart K 2 := by
  change (ProjectiveMarkedSmoothing.toTotal K ⁻¹ᵁ ProjectiveSmoothing.standardChart K 0) ⊓
    (ProjectiveMarkedSmoothing.toTotal K ⁻¹ᵁ ProjectiveSmoothing.standardChart K 1) ≤
      ProjectiveMarkedSmoothing.toTotal K ⁻¹ᵁ ProjectiveSmoothing.standardChart K 2
  rw [← Scheme.Hom.preimage_inf]
  apply Scheme.Hom.preimage_mono
  simp only [ProjectiveSmoothing.standardChart, ← Proj.basicOpen_mul,
    ProjectiveSmoothing.x_mul_y]
  rw [Proj.basicOpen_mul, Proj.basicOpen_pow _ _ 2 (by decide)]
  exact inf_le_right

end WP.Geometry.GlobalConormal
