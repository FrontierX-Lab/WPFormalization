import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIntrinsicProjCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSectionBasicOpen

/-! The actual marked section occupies both degree-one basic opens of the intrinsic nodal Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u w : B)
local instance actualNodeIntrinsicMarkOverlapRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

private abbrev A := OriginalRing u w
private abbrev D := Module.Dual (A u w) (MarkedNodeIdeal u w)
private abbrev G := symmetricPresentationGrading (A u w) (D u w)
local instance actualNodeIntrinsicMarkOverlapGrading : GradedAlgebra (G u w) :=
  symmetricPresentation_gradedAlgebra _ _

/-- The actual quotient section is entirely inside the basic open of the first dual generator. -/
theorem markedNodeIntrinsicProjCanonicalMark_preimage_left :
    markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ Proj.basicOpen (G u w)
      (symmetricPresentationGenerator (A u w) (D u w) (markedNodeDualLeft u w)) = ⊤ := by
  apply intrinsicSymmetricProjQuotientSection_basicOpen_eq_top
  simpa only [LinearEquiv.refl_apply, markedNodeIntrinsicProjLine_left] using isUnit_one (M := B)

/-- The actual quotient section is entirely inside the basic open of the second dual generator. -/
theorem markedNodeIntrinsicProjCanonicalMark_preimage_right :
    markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ Proj.basicOpen (G u w)
      (symmetricPresentationGenerator (A u w) (D u w) (markedNodeDualRight u w)) = ⊤ := by
  apply intrinsicSymmetricProjQuotientSection_basicOpen_eq_top
  simpa only [LinearEquiv.refl_apply, markedNodeIntrinsicProjLine_right] using isUnit_one (M := B)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
