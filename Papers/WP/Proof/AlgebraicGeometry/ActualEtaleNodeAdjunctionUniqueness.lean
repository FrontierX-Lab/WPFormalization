import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalDifferential
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! The fundamental relative differential determines any comparison of
the native adjunction line on a flat étale overlap of the original node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev E := actualUniversalNodeNativeAdjunction R a

local instance etaleAdjunctionUniquenessRing : CommRing (A R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

private abbrev x : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R)
private abbrev y : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R)

/-- The original two coordinates have zero common annihilator. The
comparison uses both literal Laurent restrictions over the same base. -/
theorem actualNode_coordinateMultiplication_injective :
    Function.Injective (fun z : A R a => (x R a * z, y R a * z)) := by
  intro z w h
  apply NodeLaurent.coordinate_jointly_injective R a
  apply Prod.ext
  · have hp := congrArg (NodeLaurent.coordinateMap R a false) (congrArg Prod.fst h)
    change NodeLaurent.coordinateMap R a false (x R a * z) = NodeLaurent.coordinateMap R a false (x R a * w) at hp
    rw [map_mul, map_mul, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_inner] at hp
    exact (IsUnit.mul_right_inj (LaurentPolynomial.isUnit_T (R := R) 1)).mp hp
  · have hp := congrArg (NodeLaurent.coordinateMap R a true) (congrArg Prod.snd h)
    change NodeLaurent.coordinateMap R a true (y R a * z) = NodeLaurent.coordinateMap R a true (y R a * w) at hp
    rw [map_mul, map_mul, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_outer] at hp
    exact (IsUnit.mul_right_inj (LaurentPolynomial.isUnit_T (R := R) 1)).mp hp

variable (B : Type) [CommRing B] [hAB : Algebra (A R a) B]

/-- There is still zero joint annihilator after any flat extension of the
actual nodal coordinate ring, including the genuine étale overlaps. -/
theorem actualNode_coordinateMultiplication_flat_injective [Module.Flat (A R a) B] :
    Function.Injective (fun z : B => (hAB.algebraMap (x R a) * z, hAB.algebraMap (y R a) * z)) := by
  let C := A R a
  let f : C →ₗ[C] C × C := ((LinearMap.mul C C) (x R a)).prod ((LinearMap.mul C C) (y R a))
  have hf : Function.Injective f := actualNode_coordinateMultiplication_injective R a
  intro z w h
  let e := TensorProduct.rid C B
  apply e.symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) f hf
  apply (TensorProduct.prodRight C C B C C).injective
  change TensorProduct.prodRight C C B C C (f.lTensor B (e.symm z)) =
    TensorProduct.prodRight C C B C C (f.lTensor B (e.symm w))
  simp only [e, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, TensorProduct.prodRight_tmul]
  change (z ⊗ₜ[C] (x R a * 1), z ⊗ₜ[C] (y R a * 1)) =
    (w ⊗ₜ[C] (x R a * 1), w ⊗ₜ[C] (y R a * 1))
  rw [mul_one, mul_one]
  apply Prod.ext
  · apply e.injective
    simpa only [e, TensorProduct.rid_tmul, Algebra.smul_def] using congrArg Prod.fst h
  · apply e.injective
    simpa only [e, TensorProduct.rid_tmul, Algebra.smul_def] using congrArg Prod.snd h

/-- The original native adjunction frame on the actual étale overlap. -/
def actualEtaleNodeAdjunctionFrame :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    B ≃ₗ[B] B ⊗[A R a] E R a := by
  letI := actualUniversalNodeNativeAdjunctionModule R a
  exact (TensorProduct.AlgebraTensorModule.rid (A R a) B B).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (actualUniversalNodeNativeAdjunctionFrame R a)

/-- In that frame the pullback of a native coefficient is its actual
etale base-change coefficient in the adjunction module. -/
theorem actualEtaleNodeAdjunctionFrame_algebraMap (s : A R a) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualEtaleNodeAdjunctionFrame R a B (hAB.algebraMap s) =
      (1 : B) ⊗ₜ[A R a] actualUniversalNodeNativeAdjunctionFrame R a s := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  simp only [actualEtaleNodeAdjunctionFrame, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.rid_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← LinearEquiv.map_smul, smul_eq_mul, mul_one]

variable [Algebra R B] [IsScalarTower R (A R a) B] [Algebra.Etale (A R a) B]

/-- A comparison to any framed line on the same actual étale chart is
uniquely determined by its composite with the fundamental map on differentials. -/
theorem actualEtaleNodeAdjunctionComparison_unique {L : Type} [AddCommGroup L] [Module B L]
    (frame : B ≃ₗ[B] L) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    ∀ (f g : B ⊗[A R a] E R a →ₗ[B] L),
      f.comp (actualEtaleNodeFundamentalDifferential R a B) =
        g.comp (actualEtaleNodeFundamentalDifferential R a B) → f = g := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  intro f g h
  let e := actualEtaleNodeAdjunctionFrame R a B
  have hFrame (s : B) : e s = s • e 1 := by
    rw [← e.map_smul, smul_eq_mul, mul_one]
  have hX := DFunLike.congr_fun h (D R B (hAB.algebraMap (x R a)))
  have hY := DFunLike.congr_fun h (D R B (hAB.algebraMap (y R a)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, actualEtaleNodeFundamentalDifferential_coordinates R a B |>.1,
    ← actualEtaleNodeAdjunctionFrame_algebraMap R a B, hFrame, map_smul, map_smul] at hX
  rw [LinearMap.comp_apply, LinearMap.comp_apply, actualEtaleNodeFundamentalDifferential_coordinates R a B |>.2,
    ← actualEtaleNodeAdjunctionFrame_algebraMap R a B, hFrame, map_smul, map_smul, map_neg,
    neg_smul, neg_smul, neg_inj] at hY
  have hCoeff : frame.symm (f (e 1)) = frame.symm (g (e 1)) := by
    apply actualNode_coordinateMultiplication_flat_injective R a B
    apply Prod.ext
    · simpa only [map_smul, smul_eq_mul] using congrArg frame.symm hX
    · simpa only [map_smul, smul_eq_mul] using congrArg frame.symm hY
  ext z
  obtain ⟨s, rfl⟩ := e.surjective z
  rw [hFrame, map_smul, map_smul, frame.symm.injective hCoeff]

end WP.AlgebraicGeometry.UniversalSmoothing
