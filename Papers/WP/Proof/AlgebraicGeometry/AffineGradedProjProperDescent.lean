import Papers.WP.Proof.AlgebraicGeometry.AffineGradedProjEffectiveDescent
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.Finiteness.Descent

/-! Finite-type graded projective descent supplies an actual proper
scheme over the original affine coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  (D : AffineAlgebraDescentDatum R S A) (G : ℕ → Submodule S A) [GradedAlgebra G]

/-- The invariant algebra is finite type whenever the original cover
algebra is finite type over its faithfully flat scalars. -/
theorem invariant_finiteType [Module.FaithfullyFlat R S] [Algebra.FiniteType S A] :
    Algebra.FiniteType R D.invariant := by
  let : Algebra.FiniteType S (S ⊗[R] D.invariant) :=
    Algebra.FiniteType.of_surjective D.effective.symm.toAlgHom D.effective.symm.surjective
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat S

/-- The descended projective scheme is proper over the original
coefficient scheme. The result is on the actual invariant algebra and
its degree-zero coefficient morphism. -/
theorem invariantProj_isProper_allDegrees [Module.FaithfullyFlat R S] [Algebra.FiniteType S A]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.coaction a ∈ ((G n).restrictScalars R).baseChange S)
    (hZero : G 0 = 1) :
    letI := D.invariantGradedAlgebra G hD
    IsProper (gradedProjToCoefficients (D.invariantGrade G)) := by
  let B := D.invariant
  let H := D.invariantGrade G
  let := D.invariantGradedAlgebra G hD
  let : Algebra.FiniteType R B := D.invariant_finiteType
  let : IsScalarTower R (H 0) B := ⟨fun r a b => by
    change (r • (a : B)) * b = r • ((a : B) * b)
    exact smul_mul_assoc r (a : B) b⟩
  let : Algebra.FiniteType (H 0) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (H 0) B
  have hzero : H 0 = 1 := D.invariantGrade_zero_eq_one G hD hZero
  have hs : Function.Surjective (algebraMap R (H 0)) := by
    intro x
    have hm : (x : B) ∈ (1 : Submodule R B) :=
      (congrArg (fun U : Submodule R B => (x : B) ∈ U) hzero).mp x.property
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hm
    exact ⟨r, Subtype.ext hr⟩
  let := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (algebraMap R (H 0))) hs
  change IsProper (Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (algebraMap R (H 0))))
  infer_instance

/-- The descended projective scheme is proper over the original
coefficient scheme. The result is on the actual invariant algebra and
its degree-zero coefficient morphism. -/
theorem invariantProj_isProper [Module.FaithfullyFlat R S] [Algebra.FiniteType S A]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.coaction a ∈ ((G n).restrictScalars R).baseChange S)
    (hGen : ∀ n, G n = G 1 ^ n) :
    letI := D.invariantGradedAlgebra G hD
    IsProper (gradedProjToCoefficients (D.invariantGrade G)) :=
  D.invariantProj_isProper_allDegrees G hD (by simpa only [pow_zero] using hGen 0)

end WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum
