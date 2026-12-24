import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeSequence

/-! Relations and logarithmic derivatives of the actual étale coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R B] (c : ActualAffineRelativeNodeChartMaps R C B)

theorem chart_coordinates_exact (ha : c.smoothing ∈ nonZeroDivisors C) (u v : B)
    (h : u * x c = v * y c) : ∃ t, t * y c = u ∧ t * x c = v := by
  let : Algebra R C := c.coefficient.toAlgebra
  let : Algebra (N C c.smoothing) B := c.coordinate.toAlgebra
  let : Algebra C B := (c.coordinate.comp (algebraMap C (N C c.smoothing))).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  let p := actualEtaleNodeGroundDifferentialProjection R C B c.smoothing
  let e := actualEtaleNodeAdjunctionFrame C c.smoothing B
  have he (z : Fin 2 → B) :
      actualAffineNodeDifferentialFrame c (p z) = z 0 * x c - z 1 * y c := by
    change e.symm (actualEtaleNodeGroundFundamentalDifferential R C B c.smoothing
      (actualEtaleNodeGroundDifferentialProjection R C B c.smoothing z)) = _
    unfold actualEtaleNodeGroundFundamentalDifferential actualEtaleNodeGroundDifferentialProjection
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rw [actualEtaleNodeFundamentalDifferential_wedge]
    exact e.symm_apply_apply _
  let z : Fin 2 → B := ![u,v]
  have h₀ : p z = 0 := by
    apply chart_injective c ha
    rw [he,map_zero]
    exact sub_eq_zero.mpr h
  have h₁ : actualEtaleNodeDifferentialProjection C c.smoothing B z = 0 :=
    (map_eq_zero_iff _ (actualEtaleCoefficientDifferentialIso R C B).symm.injective).mp h₀
  rw [← LinearMap.mem_ker,actualEtaleNodeDifferentialProjection_ker] at h₁
  obtain ⟨t,ht⟩ := h₁
  exact ⟨t,congrFun ht 0,congrFun ht 1⟩

def logDiff (u : B) : B := actualAffineNodeDifferentialFrame c (KaehlerDifferential.D R B u)

theorem logDiff_axes : logDiff c (x c) = x c ∧ logDiff c (y c) = -y c := by
  let : Algebra R C := c.coefficient.toAlgebra
  let : Algebra (N C c.smoothing) B := c.coordinate.toAlgebra
  let : Algebra C B := (c.coordinate.comp (algebraMap C (N C c.smoothing))).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  let p := actualEtaleNodeGroundDifferentialProjection R C B c.smoothing
  let e := actualEtaleNodeAdjunctionFrame C c.smoothing B
  have he (z : Fin 2 → B) :
      actualAffineNodeDifferentialFrame c (p z) = z 0 * x c - z 1 * y c := by
    change e.symm (actualEtaleNodeGroundFundamentalDifferential R C B c.smoothing
      (actualEtaleNodeGroundDifferentialProjection R C B c.smoothing z)) = _
    unfold actualEtaleNodeGroundFundamentalDifferential actualEtaleNodeGroundDifferentialProjection
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rw [actualEtaleNodeFundamentalDifferential_wedge]
    exact e.symm_apply_apply _
  have hb (i : Fin 2) : p (Pi.basisFun B (Fin 2) i) =
      KaehlerDifferential.D R B (c.coordinate (actualNodeOrderedCoordinate C c.smoothing i)) :=
    actualEtaleNodeGroundDifferentialProjection_basis R C B c.smoothing i
  unfold logDiff x y
  rw [← hb 0,← hb 1,he,he]
  simp [Pi.basisFun_apply,x,y]

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
