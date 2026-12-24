import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! On the original stable marked family, the actual flat comparison of
logarithmic sections reads original pure tensors by their exact pullbacks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "scalarMap" => Spec.map (CommRingCat.ofHom (algebraMap R K))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
-- The comparison evaluates the same framed original powers in the actual new frames.
/-- The actual logarithmic flat comparison maps each pure tensor to
its original pulled-back section multiplied by the original coefficient. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange_tmul
    (k : K) (x : actualStableLogarithmicFiniteFrameSectionAlgebra F) :
    actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange F (k ⊗ₜ[R] x) =
      k • actualStableLogarithmicFiniteFrameSectionAlgebra_pullback F scalarMap x := by
  let : IsProper F.prestable.projection := F.prestable.proper
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange
    actualStableLogarithmicFiniteFrameSectionAlgebra_pullback
  apply actualRankOneSectionRing_flatBaseChangeIntoFrames_tmul_groundPullback

end WP.AlgebraicGeometry.MarkedCurves
