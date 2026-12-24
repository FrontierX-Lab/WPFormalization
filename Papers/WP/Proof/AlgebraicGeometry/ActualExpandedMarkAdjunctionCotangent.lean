import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeNativeAdjunction
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpandedMarkCotangent

/-! The true expanded marking reads off the old nodal adjunction at the original chosen point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open WP.Geometry.SectionConormal WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open WP.AlgebraicGeometry.MarkedCurves
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev A := NodeTensor.CoordinateRing B (u * v)
private abbrev E := actualUniversalNodeNativeAdjunction B (u * v)
private abbrev L := LaurentPolynomial B
private abbrev I := RingHom.ker (laurentMark B).toRingHom

/-- The genuine marked point gives the coefficient action on the original
native nodal adjunction fibre. -/
@[instance_reducible] def expandedMark_originalAdjunctionCoefficientAlgebra : Algebra (A u v) B :=
  (originalMark u v).toRingHom.toAlgebra

private def markedLaurentCoordinate : I (B := B) :=
  ⟨LaurentPolynomial.T 1 - 1, by
    change laurentMark B (LaurentPolynomial.T 1 - 1) = 0
    rw [map_sub, map_one]
    change LaurentPolynomial.eval₂ (RingHom.id B) 1 (LaurentPolynomial.T 1) - 1 = 0
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    exact sub_self (1 : B)⟩

private def originalAdjunctionMarkedFibreFrame :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    B ⊗[A u v] E u v ≃ₗ[B] B := by
  letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
  letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
  exact TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (actualUniversalNodeNativeAdjunctionFrame B (u * v)).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (A u v) B B

/-- The affine conormal of the genuine new marked point identifies with
the original native adjunction line at the chosen old nodal point. -/
def expandedMark_oldAdjunctionFibreCotangentIso :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    B ⊗[A u v] E u v ≃ₗ[B] (I (B := B)).Cotangent :=
  originalAdjunctionMarkedFibreFrame u v ≪≫ₗ (expandedMark_affineCotangentLine (B := B)).symm

private theorem markedLaurentCoordinate_frame :
    expandedMark_affineCotangentLine (B := B) ((I (B := B)).toCotangent (markedLaurentCoordinate (B := B))) = 1 := by
  let : Algebra (L (B := B)) B := (laurentMark B).toRingHom.toAlgebra
  let : IsScalarTower B (L (B := B)) B := IsScalarTower.of_algebraMap_eq fun b => ((laurentMark B).commutes b).symm
  change TensorProduct.AlgebraTensorModule.rid (L (B := B)) B B
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (laurentDifferentialCoordinate B)
      (kerCotangentToTensor B (L (B := B)) B ((I (B := B)).toCotangent (markedLaurentCoordinate (B := B))))) = 1
  have hTensor : kerCotangentToTensor B (L (B := B)) B
      ((I (B := B)).toCotangent (markedLaurentCoordinate (B := B))) =
        (1 : B) ⊗ₜ[L (B := B)] D B (L (B := B)) (LaurentPolynomial.T 1 - 1) := rfl
  rw [hTensor, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  change TensorProduct.AlgebraTensorModule.rid (L (B := B)) B B
    ((1 : B) ⊗ₜ[L (B := B)] laurentDifferentialCoordinate B (D B (L (B := B)) (LaurentPolynomial.T 1 - 1))) = _
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, laurentDifferentialCoordinate_D_X,
    TensorProduct.AlgebraTensorModule.rid_tmul]
  exact @one_smul (L (B := B)) B _ (laurentMark B).toRingHom.toAlgebra.toModule.toDistribMulAction.toMulAction 1

/-- The connecting class of the ordered original ambient volume goes to
the genuine conormal class of the Laurent equation `t - 1`. -/
theorem expandedMark_oldAdjunctionFibreCotangentIso_generator :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    expandedMark_oldAdjunctionFibreCotangentIso u v ((1 : B) ⊗ₜ[A u v]
      connecting (ambientRing B) (zEquation B (u * v)) (topDifferentials B)
        (zEquation_regular B (u * v)) (volume B)) =
      (I (B := B)).toCotangent (markedLaurentCoordinate (B := B)) := by
  let : Algebra (A u v) B := expandedMark_originalAdjunctionCoefficientAlgebra u v
  let : Module (A u v) (E u v) := actualUniversalNodeNativeAdjunctionModule B (u * v)
  apply (expandedMark_affineCotangentLine (B := B)).injective
  rw [markedLaurentCoordinate_frame, ← actualUniversalNodeNativeAdjunctionFrame_one B (u * v)]
  simp only [expandedMark_oldAdjunctionFibreCotangentIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    originalAdjunctionMarkedFibreFrame, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.AlgebraTensorModule.rid_tmul]
  exact @one_smul (A u v) B _
    (expandedMark_originalAdjunctionCoefficientAlgebra u v).toModule.toDistribMulAction.toMulAction 1

/-- The actual conormal sheaf of the actual expanded node is the associated
module sheaf of the old native adjunction at the original marking. -/
def expandedMark_oldAdjunctionFibreIso :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    conormal (expandedMark u v) ≅ tilde (ModuleCat.of B (B ⊗[A u v] E u v)) := by
  letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
  letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
  exact expandedMark_conormalIso u v ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
    (expandedMark_oldAdjunctionFibreCotangentIso u v).symm.toModuleIso

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
