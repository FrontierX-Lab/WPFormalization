import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedDualCanonicalQuotient
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSection

/-! The actual marking morphism selected by the canonical quotient of the original node dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance canonicalMarkNodeRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v

/-- The quotient of the actual node dual, read over the mark's original coefficient ring. -/
def markedNodeIntrinsicProjLine :
    D u v →ₛₗ[(originalMark u v).toRingHom] B where
  toFun F := markedNodeDualCanonicalLine u v F
  map_add' F G := (markedNodeDualCanonicalLine u v).map_add F G
  map_smul' r F := (markedNodeDualCanonicalLine u v).map_smul r F

theorem markedNodeIntrinsicProjLine_left :
    markedNodeIntrinsicProjLine u v (markedNodeDualLeft u v) = 1 := by
  have h := markedNodeDualCanonicalLine_coordinates u v 0 1
  change markedNodeDualCanonicalLine u v (0 • markedNodeDualRight u v + 1 • markedNodeDualLeft u v) =
    (originalMark u v) ((0 : A u v) + 1) at h
  change markedNodeDualCanonicalLine u v (markedNodeDualLeft u v) = (1 : B)
  simpa only [zero_smul, one_smul, zero_add, map_one] using h

theorem markedNodeIntrinsicProjLine_right :
    markedNodeIntrinsicProjLine u v (markedNodeDualRight u v) = 1 := by
  have h := markedNodeDualCanonicalLine_coordinates u v 1 0
  change markedNodeDualCanonicalLine u v (1 • markedNodeDualRight u v + 0 • markedNodeDualLeft u v) =
    (originalMark u v) ((1 : A u v) + 0) at h
  change markedNodeDualCanonicalLine u v (markedNodeDualRight u v) = (1 : B)
  simpa only [zero_smul, one_smul, add_zero, map_one] using h

/-- The actual marked point in the intrinsic projective expansion is the
canonical quotient section, with the original coefficient morphism. -/
def markedNodeIntrinsicProjCanonicalMark :
    Spec (CommRingCat.of B) ⟶ intrinsicSymmetricProj (A u v) (D u v) :=
  intrinsicSymmetricProjQuotientSection (originalMark u v).toRingHom (markedNodeIntrinsicProjLine u v)
    (markedNodeDualCanonicalLine_surjective u v) (LinearEquiv.refl B B)

theorem markedNodeIntrinsicProjCanonicalMark_over :
    markedNodeIntrinsicProjCanonicalMark u v ≫ intrinsicSymmetricProj_toBase (A u v) (D u v) =
      Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom) :=
  intrinsicSymmetricProjQuotientSection_over _ _ _ _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
