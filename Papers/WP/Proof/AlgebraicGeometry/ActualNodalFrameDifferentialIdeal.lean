import Papers.WP.Proof.AlgebraicGeometry.ActualValuatedDifferentialIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalCanonicalNativeFrame

/-! The fundamental differential in the genuine étale node chart generates
its image ideal by the differentials of the two signed coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R C B : Type} [CommRing R] [CommRing C] [CommRing B] [Algebra R B]

private abbrev N (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a

/-- Read the fundamental differential on the native frame. -/
abbrev actualNodalFrameDerivative (c : ActualAffineRelativeNodeChartMaps R C B) :=
  (actualAffineNodeDifferentialFrame c).compDer (D R B)

private theorem fromWedge {P : (Fin 2 → B) →ₗ[B] Ω[B⁄R]} (hp : Function.Surjective P)
    (f : Ω[B⁄R] →ₗ[B] B) (x y : B)
    (hx : P (Pi.basisFun B (Fin 2) 0) = D R B x)
    (hy : P (Pi.basisFun B (Fin 2) 1) = D R B y)
    (hw : ∀ z, f (P z) = z 0 * x - z 1 * y) :
    let δ := f.compDer (D R B)
    actualDifferentialIdeal δ ≤ Ideal.span (δ '' (actualDifferentialIdeal δ : Set B)) := by
  intro δ
  apply actualDifferentialIdeal_of_eigenvectors δ {x,y}
  · intro b hb
    obtain rfl | rfl := Set.mem_insert_iff.mp hb
    · refine ⟨1, isUnit_one, ?_⟩
      change f (D R B b) = _
      rw [← hx, hw]
      simp [Pi.basisFun_apply]
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      change f (D R B b) = _
      rw [← hy, hw]
      simp [Pi.basisFun_apply]
  · intro b
    change f (D R B b) ∈ _
    obtain ⟨z,hz⟩ := hp (D R B b)
    rw [← hz,hw]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1450000 in
-- Read the native differential in the actual ordered coordinates, including an étale ground change.
/-- On the genuine affine étale node, the derivative of the differential ideal
already generates it, before descending from the chart. -/
theorem actualAffineNodeDifferentialFrame_ideal (c : ActualAffineRelativeNodeChartMaps R C B) :
    actualDifferentialIdeal (actualNodalFrameDerivative c) ≤
      Ideal.span (actualNodalFrameDerivative c ''
        (actualDifferentialIdeal (actualNodalFrameDerivative c) : Set B)) := by
  let : Algebra R C := c.coefficient.toAlgebra
  let : Algebra (N C c.smoothing) B := c.coordinate.toAlgebra
  let : Algebra C B := (c.coordinate.comp (algebraMap C (N C c.smoothing))).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  refine fromWedge (actualEtaleNodeGroundDifferentialProjection_surjective R C B c.smoothing)
    (actualAffineNodeDifferentialFrame c) _ _
    (actualEtaleNodeGroundDifferentialProjection_basis R C B c.smoothing 0)
    (actualEtaleNodeGroundDifferentialProjection_basis R C B c.smoothing 1) ?_
  intro z
  let e := actualEtaleNodeAdjunctionFrame C c.smoothing B
  have h := actualEtaleNodeFundamentalDifferential_wedge (B := B) (C := C)
    (a := c.smoothing) z
  change e.symm (actualEtaleNodeGroundFundamentalDifferential R C B c.smoothing
    (actualEtaleNodeGroundDifferentialProjection R C B c.smoothing z)) = _
  unfold actualEtaleNodeGroundFundamentalDifferential actualEtaleNodeGroundDifferentialProjection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [h]
  exact e.symm_apply_apply _

end WP.AlgebraicGeometry.MarkedCurves
