import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionSmoothOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionCocycle

/-! On the actual smooth part of an étale node chart, projectivity of
relative differentials makes the native adjunction comparison invertible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R C B : Type) [CommRing R] [CommRing C] [CommRing B] (a : C)

private abbrev A := NodeTensor.CoordinateRing C a
private abbrev E := actualUniversalNodeNativeAdjunction C a
local instance etaleNodeSmoothAdjunctionRing (S : Type) [CommRing S] (s : S) : CommRing (A S s) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing S s))
variable [Algebra (A C a) B] [Algebra C B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]

private abbrev X := algebraMap (A C a) B (actualNodeOrderedCoordinate C a 0)
private abbrev Y := algebraMap (A C a) B (actualNodeOrderedCoordinate C a 1)

/-- A projective relative differential module forces the two original node
coordinates to generate the unit ideal, since the actual relation splits. -/
theorem actualEtaleNode_coordinates_span_one_of_projective [Module.Projective B Ω[B⁄C]] :
    ∃ u v : B, u * X C B a + v * Y C B a = 1 := by
  let p := actualEtaleNodeDifferentialProjection C a B
  let d := actualEtaleNodeDifferentialRelation C a B
  let i := LinearMap.toSpanSingleton B (Fin 2 → B) d
  have h : Function.Exact i p := LinearMap.exact_iff.mpr (actualEtaleNodeDifferentialProjection_ker C a B)
  have hinj := actualEtaleNodeDifferentialRelation_injective C a B
  have hsurj := actualEtaleNodeDifferentialProjection_surjective C a B
  obtain ⟨l, hl⟩ := ((h.split_tfae'.out 1 2 rfl rfl).mp
    ⟨hinj, Module.projective_lifting_property _ _ hsurj⟩).2
  let e := Pi.basisFun B (Fin 2)
  have hd : d = (Y C B a) • e 0 + (X C B a) • e 1 := by
    ext i
    fin_cases i <;> simp [d, actualEtaleNodeDifferentialRelation, e, Pi.basisFun_apply, Algebra.algebraMap_eq_smul_one]
  have hl₁ := DFunLike.congr_fun hl (1 : B)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, i, LinearMap.toSpanSingleton_apply_one] at hl₁
  rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hl₁
  exact ⟨l (e 1), l (e 0), by simpa only [mul_comm, add_comm] using hl₁⟩

variable [Algebra R C] [Algebra R B] [IsScalarTower R C B] [Algebra.FormallyEtale R C] [Algebra.FormallySmooth R B]

/-- On the actual smooth-node overlap the native adjunction line is
canonically the Kähler module over the original relative base. -/
def actualEtaleNodeGroundAdjunctionSmoothIso :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    Ω[B⁄R] ≃ₗ[B] B ⊗[A C a] E C a := by
  letI := actualUniversalNodeNativeAdjunctionModule C a
  letI : Module.Projective B Ω[B⁄C] :=
    Module.Projective.of_equiv' (actualEtaleCoefficientDifferentialIso R C B)
  let h := actualEtaleNode_coordinates_span_one_of_projective C B a
  exact actualEtaleCoefficientDifferentialIso R C B ≪≫ₗ
    actualEtaleNodeAdjunctionSmoothOverlapIso C B a h.choose h.choose_spec.choose h.choose_spec.choose_spec

/-- The smooth comparison is induced by the same actual fundamental map
used in the node-node descent cocycle. -/
theorem actualEtaleNodeGroundAdjunctionSmoothIso_toLinearMap :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    (actualEtaleNodeGroundAdjunctionSmoothIso R C B a).toLinearMap =
      actualEtaleNodeGroundFundamentalDifferential R C B a :=
  rfl

variable (D : Type) [CommRing D] [Algebra R D] [Algebra D B] [IsScalarTower R D B] [Algebra.FormallyEtale R D]
  (b : D) [Algebra (A D b) B] [IsScalarTower D (A D b) B] [Algebra.Etale (A D b) B]

/-- Through a smooth overlap, the two node charts have the same comparison
as the direct native relative adjunction transition. -/
theorem actualEtaleNodeGroundAdjunctionComparison_viaSmooth :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    (actualEtaleNodeGroundAdjunctionSmoothIso R C B a).symm ≪≫ₗ
      actualEtaleNodeGroundAdjunctionSmoothIso R D B b =
        actualEtaleNodeGroundAdjunctionComparison R C D B a b := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  apply actualEtaleNodeGroundAdjunctionComparison_eq R C D B a b
  apply LinearMap.ext
  intro z
  let left := actualEtaleNodeGroundAdjunctionSmoothIso R C B a
  let right := actualEtaleNodeGroundAdjunctionSmoothIso R D B b
  change right (left.symm (left z)) = right z
  rw [LinearEquiv.symm_apply_apply]

end WP.AlgebraicGeometry.UniversalSmoothing
