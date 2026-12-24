import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionUniqueness
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeCotangentDeterminant
import Mathlib.Tactic.FinCases

/-! The actual Kähler module of the node has the original exact free
resolution after pullback to any étale overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Algebra Algebra.Extension KaehlerDifferential TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev P := actualUniversalNodeCotangentExtension R a
private abbrev F := actualUniversalNodeCotangentBasis R a
local instance etaleNodeResolutionRing : CommRing (A R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

/-- The two ordered coordinates in the actual nodal coordinate algebra. -/
def actualNodeOrderedCoordinate (i : Fin 2) : A R a :=
  actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X i)

/-- The first coordinate is the original first branch coordinate. -/
theorem actualNodeOrderedCoordinate_zero :
    actualNodeOrderedCoordinate R a 0 = Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R) := by
  change Ideal.Quotient.mk (NodeTensor.equationIdeal R a)
    ((Polynomial.Bivariate.equivMvPolynomial R).symm (MvPolynomial.X 0)) = _
  rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
  rfl

/-- The second coordinate is the original second branch coordinate. -/
theorem actualNodeOrderedCoordinate_one :
    actualNodeOrderedCoordinate R a 1 = Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R) := by
  change Ideal.Quotient.mk (NodeTensor.equationIdeal R a)
    ((Polynomial.Bivariate.equivMvPolynomial R).symm (MvPolynomial.X 1)) = _
  rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
  rfl

private theorem originalDifferentialColumn :
    (F R a).equivFun ((P R a).cotangentComplex (actualUniversalNodeRelationCotangent R a)) =
      ![actualNodeOrderedCoordinate R a 1, actualNodeOrderedCoordinate R a 0] := by
  ext i
  fin_cases i
  · exact actualUniversalNodeCotangentComplex_coordinate_zero R a
  · exact actualUniversalNodeCotangentComplex_coordinate_one R a

private theorem originalDifferentialReadout (i : Fin 2) :
    (P R a).toKaehler (F R a i) = D R (A R a) (actualNodeOrderedCoordinate R a i) :=
  (actualUniversalNodeCotangentGenerators R a).toKaehler_cotangentSpaceBasis i

variable (B : Type) [CommRing B] [hAB : Algebra (A R a) B] [Algebra R B]
    [IsScalarTower R (A R a) B] [Algebra.Etale (A R a) B]

private abbrev F' := (F R a).baseChange B
private abbrev E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (A R a) B

/-- The two original coordinate differentials generate the actual Kähler
module on an étale chart of the literal node. -/
def actualEtaleNodeDifferentialProjection : (Fin 2 → B) →ₗ[B] Ω[B⁄R] :=
  (E R a B).toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor B B (P R a).toKaehler) ∘ₗ
    (F' R a B).equivFun.symm.toLinearMap

/-- The original relation vector read on the same actual étale chart. -/
def actualEtaleNodeDifferentialRelation : Fin 2 → B :=
  ![hAB.algebraMap (actualNodeOrderedCoordinate R a 1), hAB.algebraMap (actualNodeOrderedCoordinate R a 0)]

/-- The actual coordinate map is surjective before any choice of chart transition. -/
theorem actualEtaleNodeDifferentialProjection_surjective :
    Function.Surjective (actualEtaleNodeDifferentialProjection R a B) :=
  (E R a B).surjective.comp ((LinearMap.lTensor_surjective B (P R a).toKaehler_surjective).comp
    (F' R a B).equivFun.symm.surjective)

private def relationChange :=
  (TensorProduct.AlgebraTensorModule.rid (A R a) B B).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (actualUniversalNodeCotangentRelationFrame R a)

omit [Algebra R B] [IsScalarTower R (A R a) B] [Algebra.Etale (A R a) B] in
private theorem relationChange_readout (t : B) :
    (F' R a B).equivFun
      ((TensorProduct.AlgebraTensorModule.lTensor B B (P R a).cotangentComplex) (relationChange R a B t)) =
        t • actualEtaleNodeDifferentialRelation R a B := by
  simp only [relationChange, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.rid_symm_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    actualUniversalNodeCotangentRelationFrame_one, TensorProduct.AlgebraTensorModule.lTensor_tmul]
  have h := originalDifferentialColumn R a
  ext i
  have hh := congrFun h i
  simp only [Module.Basis.equivFun_apply] at hh
  simp only [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, hh,
    Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  fin_cases i <;> simp [actualEtaleNodeDifferentialRelation, mul_comm]

/-- Exact equality of the kernel and the free nodal relation on the actual
étale overlap, by its flat base change of the native cotangent complex. -/
theorem actualEtaleNodeDifferentialProjection_ker :
    (actualEtaleNodeDifferentialProjection R a B).ker =
      LinearMap.range (LinearMap.toSpanSingleton B (Fin 2 → B) (actualEtaleNodeDifferentialRelation R a B)) := by
  let p := (P R a)
  let L := TensorProduct.AlgebraTensorModule.lTensor B B p.cotangentComplex
  let D₀ := TensorProduct.AlgebraTensorModule.lTensor B B p.toKaehler
  let φ := (F' R a B).equivFun
  let θ := E R a B
  have hExact : Function.Exact L D₀ := Module.Flat.lTensor_exact B p.exact_cotangentComplex_toKaehler
  ext x
  change θ (D₀ (φ.symm x)) = 0 ↔ ∃ t, t • actualEtaleNodeDifferentialRelation R a B = x
  rw [map_eq_zero_iff θ θ.injective, hExact]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := (relationChange R a B).surjective s
    exact ⟨t, (relationChange_readout R a B t).symm.trans ((congrArg φ hs).trans (φ.apply_symm_apply x))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨relationChange R a B t, φ.injective ((relationChange_readout R a B t).trans (φ.apply_symm_apply _).symm)⟩

omit [Algebra R B] [IsScalarTower R (A R a) B] in
/-- The actual relation generator is regular as a map into the two free
coordinate directions even over nonreduced bases. -/
theorem actualEtaleNodeDifferentialRelation_injective :
    Function.Injective (LinearMap.toSpanSingleton B (Fin 2 → B) (actualEtaleNodeDifferentialRelation R a B)) := by
  intro s t h
  apply actualNode_coordinateMultiplication_flat_injective R a B
  apply Prod.ext
  · have hu := congrFun h 1
    simpa only [LinearMap.toSpanSingleton_apply, Pi.smul_apply,
      actualEtaleNodeDifferentialRelation, Matrix.cons_val_one, Matrix.cons_val_zero,
      actualNodeOrderedCoordinate_zero, smul_eq_mul, mul_comm] using hu
  · have hu := congrFun h 0
    simpa only [LinearMap.toSpanSingleton_apply, Pi.smul_apply,
      actualEtaleNodeDifferentialRelation, Matrix.cons_val_zero, actualNodeOrderedCoordinate_one,
      smul_eq_mul, mul_comm] using hu

/-- Each standard generator of the free coordinate plane maps to the actual
relative differential of that coordinate. -/
theorem actualEtaleNodeDifferentialProjection_basis (i : Fin 2) :
    actualEtaleNodeDifferentialProjection R a B (Pi.basisFun B (Fin 2) i) =
      D R B (hAB.algebraMap (actualNodeOrderedCoordinate R a i)) := by
  let φ := (F' R a B).equivFun
  have h : φ.symm (Pi.basisFun B (Fin 2) i) = F' R a B i := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.basisFun_apply]
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  change E R a B (TensorProduct.AlgebraTensorModule.lTensor B B (P R a).toKaehler (φ.symm _)) = _
  rw [h, Module.Basis.baseChange_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul, originalDifferentialReadout]
  apply (E R a B).symm.injective
  rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end WP.AlgebraicGeometry.UniversalSmoothing
