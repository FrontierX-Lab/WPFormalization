import Papers.WP.Proof.Geometry.Node.OriginalConicAdjunctionCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartMaps

/-! The original relative Z chart is the literal standard node, with its
original parameter and both original normalized coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K
private abbrev N := NodeTensor.CoordinateRing (S K) (markedParameter K)

local instance markedZGroundAlgebra : Algebra (S K) (markedZRing K) :=
  (zGround K).toAlgebra

private def markedZBivariateQuotient : baseZQuotient K ≃ₐ[S K] N K :=
  Ideal.quotientEquivAlg _ _ (zBivariateEquiv (S K)) (by
    rw [relationIdeal, NodeTensor.equationIdeal, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a})
      (zBivariateEquiv_equation (S K) (markedParameter K)).symm)

/-- The native standard relative node and the true original affine chart
are isomorphic over the unchanged ground. -/
def markedZCanonicalCoordinateIso : N K ≃ₐ[S K] markedZRing K where
  __ := (markedZBivariateQuotient K).symm.toRingEquiv.trans (zOriginalQuotientEquiv K)
  commutes' r := by
    change zOriginalQuotientEquiv K ((markedZBivariateQuotient K).symm (algebraMap _ _ r)) =
      zGround K r
    rw [AlgEquiv.commutes]
    exact zOriginalQuotientEquiv_ground K r

theorem markedZCanonicalCoordinateIso_inner :
    markedZCanonicalCoordinateIso K (Ideal.Quotient.mk _ (WP.Geometry.NodeAlgebra.innerX (S K))) =
      zCoordinate K 0 := by
  have h : markedZBivariateQuotient K (quotientZCoordinate K 0) =
      Ideal.Quotient.mk _ (WP.Geometry.NodeAlgebra.innerX (S K)) := by
    simp [markedZBivariateQuotient, quotientZCoordinate, WP.Geometry.NodeAlgebra.innerX]
  rw [← h]
  change zOriginalQuotientEquiv K ((markedZBivariateQuotient K).symm
    (markedZBivariateQuotient K (quotientZCoordinate K 0))) = _
  rw [AlgEquiv.symm_apply_apply, zOriginalQuotientEquiv_coordinate]

theorem markedZCanonicalCoordinateIso_outer :
    markedZCanonicalCoordinateIso K (Ideal.Quotient.mk _ (WP.Geometry.NodeAlgebra.outerY (S K))) =
      zCoordinate K 1 := by
  have h : markedZBivariateQuotient K (quotientZCoordinate K 1) =
      Ideal.Quotient.mk _ (WP.Geometry.NodeAlgebra.outerY (S K)) := by
    simp [markedZBivariateQuotient, quotientZCoordinate, WP.Geometry.NodeAlgebra.outerY]
  rw [← h]
  change zOriginalQuotientEquiv K ((markedZBivariateQuotient K).symm
    (markedZBivariateQuotient K (quotientZCoordinate K 1))) = _
  rw [AlgEquiv.symm_apply_apply, zOriginalQuotientEquiv_coordinate]

/-- The original marked Z chart supplies the actual canonical-module
node chart, with isomorphisms on the coefficient and coordinate rings. -/
def markedZCanonicalNodeChart : ActualAffineRelativeNodeChartMaps (S K) (S K) (markedZRing K) where
  smoothing := markedParameter K
  coefficient := RingHom.id _
  coordinate := (markedZCanonicalCoordinateIso K).toRingHom
  coefficient_etale := RingHom.Etale.of_bijective Function.bijective_id
  coordinate_etale := RingHom.Etale.of_bijective (markedZCanonicalCoordinateIso K).bijective
  ground_eq := by
    apply RingHom.ext
    intro r
    exact (markedZCanonicalCoordinateIso K).commutes r

end WP.Geometry.GlobalConormal
