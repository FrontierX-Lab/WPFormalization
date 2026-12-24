import Papers.WP.Proof.Geometry.Node.PolynomialFractionReciprocal
import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityChart
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The actual infinity chart sits in the unchanged fraction field by U1/U0 ↦ 1/T.
The fraction-ring and integral-closure claims below use precisely that scalar map. -/
noncomputable section
namespace WP.Geometry.ProjectiveLineInfinity
open Polynomial PolynomialFractionReciprocal
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def ground : K →+* Chart K :=
  (HomogeneousLocalization.fromZeroRingHom (ProjectiveNodeComponents.lineGrading K) _).comp
    (algebraMap K (ProjectiveNodeComponents.lineGrading K 0))
scoped instance groundAlgebra : Algebra K (Chart K) := (ground K).toAlgebra
open scoped WP.Geometry.ProjectiveLineInfinity

theorem polynomialEquiv_ground_map (c : K) :
    polynomialEquiv K (ground K c) = Polynomial.C c := by
  exact polynomialEquiv_ground K c

def fractionEmbedding : Chart K →+* F K :=
  (reciprocal K).toRingHom.comp
    ((algebraMap K[X] (F K)).comp (polynomialEquiv K).toRingHom)

theorem fractionEmbedding_ground (c : K) :
    fractionEmbedding K (ground K c) = algebraMap K (F K) c := by
  change reciprocal K (algebraMap K[X] (F K) (polynomialEquiv K (ground K c))) = _
  rw [polynomialEquiv_ground_map]
  change reciprocal K (algebraMap K[X] (F K) (algebraMap K K[X] c)) = _
  rw [← IsScalarTower.algebraMap_apply K K[X] (F K) c, AlgEquiv.commutes]

def fractionEmbeddingAlgHom : Chart K →ₐ[K] F K where
  __ := fractionEmbedding K
  commutes' := fractionEmbedding_ground K

scoped instance fractionAlgebra : Algebra (Chart K) (F K) := (fractionEmbedding K).toAlgebra
open scoped WP.Geometry.ProjectiveLineInfinity

@[simp] theorem fractionEmbedding_coordinate : fractionEmbedding K (coordinate K) =
    (PolynomialFractionReciprocal.coordinate K)⁻¹ := by
  change reciprocal K (algebraMap K[X] (F K) (polynomialEquiv K (coordinate K))) = _
  rw [polynomialEquiv_coordinate]
  exact reciprocal_coordinate K

theorem fractionEmbedding_injective : Function.Injective (fractionEmbedding K) :=
  (reciprocal K).injective.comp
    ((IsFractionRing.injective K[X] (F K)).comp (polynomialEquiv K).injective)

scoped instance fractionFaithful : FaithfulSMul (Chart K) (F K) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (fractionEmbedding_injective K)

scoped instance fractionRing : IsFractionRing (Chart K) (F K) := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, h⟩ := IsFractionRing.div_surjective K[X] (reciprocal K z)
  refine ⟨(polynomialEquiv K).symm p, (polynomialEquiv K).symm q, ?_⟩
  have hh := congrArg (reciprocal K) h
  change z = reciprocal K (algebraMap K[X] (F K)
    (polynomialEquiv K ((polynomialEquiv K).symm p))) /
    reciprocal K (algebraMap K[X] (F K)
      (polynomialEquiv K ((polynomialEquiv K).symm q)))
  simpa only [RingEquiv.apply_symm_apply, map_div₀, reciprocal_twice] using hh.symm

scoped instance chartDomain : IsDomain (Chart K) :=
  (polynomialEquiv K).toMulEquiv.isDomain _

scoped instance chartIntegrallyClosed : IsIntegrallyClosed (Chart K) :=
  IsIntegrallyClosed.of_equiv (polynomialEquiv K).symm

scoped instance chartIsIntegralClosure : IsIntegralClosure (Chart K) (Chart K) (F K) := by
  infer_instance

theorem integral_iff_chart (z : F K) : IsIntegral (Chart K) z ↔
    ∃ a : Chart K, fractionEmbedding K a = z :=
  IsIntegralClosure.isIntegral_iff

def closureEquiv : Chart K ≃ₐ[Chart K] integralClosure (Chart K) (F K) :=
  IsIntegralClosure.equiv (Chart K) (Chart K) (F K) (integralClosure (Chart K) (F K))

end WP.Geometry.ProjectiveLineInfinity
