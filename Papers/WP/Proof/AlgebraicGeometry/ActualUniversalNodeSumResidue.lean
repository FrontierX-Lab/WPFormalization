import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeNativeAdjunction

/-! The original affine nodal residue agrees with the differential of the
sum coordinate multiplied by the derivative from its quadratic presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open KaehlerDifferential WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev B := SmoothOverlap R a
private abbrev x := nodeOverlapXUnit R a
private abbrev y := nodeOverlapYUnit R a
private abbrev dx := D R (B R a) (x R a : B R a)
private abbrev dy := D R (B R a) (y R a : B R a)

private abbrev η := (↑((x R a)⁻¹) : B R a) • dx R a

/-- The actual Kähler differential of the sum of the original two coordinates
is the derivative (x-y) times the genuine node residue. -/
theorem actualUniversalNodeSumDifferential_eq_residue :
    D R (B R a) ((x R a : B R a) + (y R a : B R a)) =
      ((x R a : B R a) - (y R a : B R a)) • η R a := by
  have hx : (x R a : B R a) • η R a = dx R a := by
    rw [← mul_smul, Units.mul_inv, one_smul]
  have hy : (y R a : B R a) • η R a = -dy R a := by
    have hη : η R a = -((↑((y R a)⁻¹) : B R a) • dy R a) :=
      nodeOverlap_logDifferential_eq R a
    rw [hη, smul_neg, ← mul_smul, Units.mul_inv, one_smul]
  rw [map_add, sub_smul, hx, hy, sub_neg_eq_add]

/-- The actual ambient Ext generator has the genuine quadratic derivative
normalization on the original smooth overlap. -/
theorem actualUniversalNodeNativeAdjunction_sumDerivative :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    D R (B R a) ((x R a : B R a) + (y R a : B R a)) =
      ((x R a : B R a) - (y R a : B R a)) •
        actualUniversalNodeNativeAdjunction_residueX R a
          (connecting (ambientRing R) (zEquation R a) (topDifferentials R)
            (zEquation_regular R a) (volume R)) := by
  let : Module (CoordinateRing R a) (actualUniversalNodeNativeAdjunction R a) :=
    actualUniversalNodeNativeAdjunctionModule R a
  rw [actualUniversalNodeNativeAdjunction_residueX_generator]
  exact actualUniversalNodeSumDifferential_eq_residue R a

end WP.AlgebraicGeometry.UniversalSmoothing
