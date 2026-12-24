import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeInjection
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialFrame

/-! The node correction is the quotient by the two actual branch coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R B] (c : ActualAffineRelativeNodeChartMaps R C B)

def x : B := c.coordinate (actualNodeOrderedCoordinate C c.smoothing 0)
def y : B := c.coordinate (actualNodeOrderedCoordinate C c.smoothing 1)

def singular : Ideal B := Ideal.span {x c,y c}

private theorem coefficients (b : B) :
    b ∈ LinearMap.range (actualAffineNodeDifferentialFrame c) ↔
      ∃ z : Fin 2 → B, z 0 * x c - z 1 * y c = b := by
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
  constructor
  · rintro ⟨ω,hω⟩
    obtain ⟨z,hz⟩ := actualEtaleNodeGroundDifferentialProjection_surjective R C B c.smoothing ω
    exact ⟨z,(he z).symm.trans ((congrArg (actualAffineNodeDifferentialFrame c) hz).trans hω)⟩
  · rintro ⟨z,hz⟩
    exact ⟨p z,(he z).trans hz⟩

theorem fundamental_range :
    LinearMap.range (actualAffineNodeDifferentialFrame c) = singular c := by
  ext b
  rw [coefficients,singular,Ideal.mem_span_pair]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z 0,-z 1,by rw [neg_mul,sub_eq_add_neg]⟩
  · rintro ⟨u,v,rfl⟩
    refine ⟨![u,-v],?_⟩
    change u * x c - (-v) * y c = _
    rw [neg_mul,sub_neg_eq_add]

theorem singular_eq (d : ActualAffineRelativeNodeChartMaps R D B) : singular c = singular d := by
  suffices h : ∀ {S T : Type} [CommRing S] [CommRing T]
      (e : ActualAffineRelativeNodeChartMaps R S B) (f : ActualAffineRelativeNodeChartMaps R T B),
      singular e ≤ singular f from le_antisymm (h c d) (h d c)
  intro S T _ _ e f
  rw [← fundamental_range,← fundamental_range]
  rintro b ⟨u,rfl⟩
  exact ⟨((e.frameUnit f)⁻¹ : Bˣ).val • u,by
    rw [map_smul,actualAffineNodeDifferentialFrame_changeFrame e f,smul_eq_mul,
      ← mul_assoc,Units.inv_mul,one_mul]⟩

theorem fundamental_exact :
    Function.Exact (actualAffineNodeDifferentialFrame c) (singular c).mkQ := by
  rw [LinearMap.exact_iff,Submodule.ker_mkQ,fundamental_range]

theorem chart_injective (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (actualAffineNodeDifferentialFrame c) := by
  let : Algebra R C := c.coefficient.toAlgebra
  let : Algebra (N C c.smoothing) B := c.coordinate.toAlgebra
  let : Algebra C B := (c.coordinate.comp (algebraMap C (N C c.smoothing))).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  let e := actualEtaleNodeAdjunctionFrame C c.smoothing B
  let κ := actualEtaleCoefficientDifferentialIso R C B
  exact e.symm.injective.comp ((etale_injective B ha).comp κ.injective)

theorem chart_sequence (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (actualAffineNodeDifferentialFrame c) ∧
    Function.Exact (actualAffineNodeDifferentialFrame c) (singular c).mkQ ∧
    Function.Surjective (singular c).mkQ :=
  ⟨chart_injective c ha,fundamental_exact c,(singular c).mkQ_surjective⟩

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
