import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundScalars

/-! The original logarithmic sections pull back with the actual
structural scalars along arbitrary affine maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K]
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
-- The affine square identifies the two structural scalar maps on the actual frames.
/-- The original logarithmic pullback on structural scalars is exactly
the given affine ring map, including arbitrary nonflat changes. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_pullback_algebraMap
    (k : R →+* K) (r : R) :
    let f := Spec.map (CommRingCat.ofHom k)
    actualStableLogarithmicFiniteFrameSectionAlgebra_pullback F f
        (algebraMap R (actualStableLogarithmicFiniteFrameSectionAlgebra F) r) =
      algebraMap K (actualStableLogarithmicFiniteFrameSectionAlgebra (cartesianStableFamily F f))
        (k r) := by
  intro f
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_pullback
  apply actualRankOneSectionRing_groundPullbackToFrames_algebraMap
  exact pullback.condition

end WP.AlgebraicGeometry.MarkedCurves
