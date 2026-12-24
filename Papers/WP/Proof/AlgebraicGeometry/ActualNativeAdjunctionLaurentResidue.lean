import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeNativeAdjunction
import Papers.WP.Proof.Geometry.Node.OriginalConicExtResidueTransitions

/-! The actual nodal adjunction joins the relative cotangent on each full Laurent open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open KaehlerDifferential TensorProduct
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R) (b : Bool)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev L := LaurentPolynomial R
private abbrev E := actualUniversalNodeNativeAdjunction R a

/-- The two actual Laurent charts carry the scalar actions of the original
nodal coordinate ring through their respective open immersions. -/
@[instance_reducible] def actualNodeLaurentAlgebra : Algebra (A R a) (L R) :=
  (NodeLaurent.coordinateMap R a b).toRingHom.toAlgebra

private def residueUnit : (L R)ˣ :=
  if b then -(LaurentPolynomial.isUnit_T (R := R) (-1)).unit
  else (LaurentPolynomial.isUnit_T (R := R) (-1)).unit

private theorem residueUnit_val :
    ((residueUnit R b : (L R)ˣ) : L R) =
      if b then -(LaurentPolynomial.T (-1) : L R) else LaurentPolynomial.T (-1) := by
  cases b <;> simp [residueUnit, IsUnit.unit_spec]

/-- The native adjunction module restricted to either actual Laurent open
is the original module of relative Kähler differentials on that open. -/
def actualNativeAdjunctionLaurentResidue :
    letI := actualNodeLaurentAlgebra R a b
    letI := actualUniversalNodeNativeAdjunctionModule R a
    L R ⊗[A R a] E R a ≃ₗ[L R] Ω[L R⁄R] := by
  letI := actualNodeLaurentAlgebra R a b
  letI := actualUniversalNodeNativeAdjunctionModule R a
  exact TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (L R) (L R))
      (actualUniversalNodeNativeAdjunctionFrame R a).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (A R a) (L R) (L R) ≪≫ₗ
    LinearEquiv.smulOfUnit (residueUnit R b) ≪≫ₗ
    (laurentDifferentialCoordinate R).symm

private theorem laurentDifferentialCoordinate_symm_one :
    (laurentDifferentialCoordinate R).symm 1 = D R (L R) (LaurentPolynomial.T 1) := by
  rw [← laurentDifferentialCoordinate_D_X R, LinearEquiv.symm_apply_apply]

/-- The dualizing candidate has the intrinsic sign and the genuine
logarithmic normalization after restriction to either Laurent open. -/
theorem actualNativeAdjunctionLaurentResidue_generator :
    letI := actualNodeLaurentAlgebra R a b
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualNativeAdjunctionLaurentResidue R a b
      (1 ⊗ₜ[A R a] connecting (ambientRing R) (zEquation R a) (topDifferentials R)
        (zEquation_regular R a) (volume R)) =
      if b then -logarithmicDifferential R else logarithmicDifferential R := by
  let : Algebra (A R a) (L R) := actualNodeLaurentAlgebra R a b
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  rw [← actualUniversalNodeNativeAdjunctionFrame_one R a]
  simp only [actualNativeAdjunctionLaurentResidue, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul]
  have hOne := @one_smul (A R a) (L R) _
    (actualNodeLaurentAlgebra R a b).toModule.toDistribMulAction.toMulAction (1 : L R)
  rw [hOne]
  change (laurentDifferentialCoordinate R).symm ((residueUnit R b : L R) • (1 : L R)) = _
  rw [map_smul, laurentDifferentialCoordinate_symm_one, residueUnit_val]
  cases b <;> simp [logarithmicDifferential]

end WP.AlgebraicGeometry.UniversalSmoothing
