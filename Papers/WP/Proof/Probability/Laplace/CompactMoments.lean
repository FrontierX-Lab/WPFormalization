import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set Topology BoundedContinuousFunction
open scoped _root_.Topology

/-- The ordinary countable product of closed unit intervals. -/
abbrev CompactCube (I : Type*) := I → Set.Icc (0 : ℝ) 1

variable {I : Type*}

/-- The actual coordinate function on a compact cube. -/
def cubeCoordinate (i : I) : CompactCube I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (x i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

@[simp] theorem cubeCoordinate_apply (i : I) (x : CompactCube I) :
    cubeCoordinate i x = (x i : ℝ) := rfl

/-- Evaluation of a finite multivariate polynomial in the actual cube coordinates. -/
def cubePolynomialHom : MvPolynomial I ℝ →ₐ[ℝ] (CompactCube I →ᵇ ℝ) :=
  MvPolynomial.aeval cubeCoordinate

@[simp] theorem cubePolynomialHom_X (i : I) :
    cubePolynomialHom (MvPolynomial.X i) = cubeCoordinate i := MvPolynomial.aeval_X cubeCoordinate i

/-- Real polynomial functions form a star subalgebra; the star is ordinary real conjugation. -/
def cubePolynomialAlgebra : StarSubalgebra ℝ (CompactCube I →ᵇ ℝ) :=
  { (cubePolynomialHom (I := I)).range with
    star_mem' := by
      intro f hf
      have hs : star f = f := by ext x; simp
      rw [hs]
      exact hf }

lemma cubePolynomialHom_monomial (d : I →₀ ℕ) (r : ℝ) (x : CompactCube I) :
    cubePolynomialHom (MvPolynomial.monomial d r) x =
      r * ∏ i ∈ d.support, (x i : ℝ) ^ d i := by
  simp [cubePolynomialHom, MvPolynomial.aeval_monomial, Finsupp.prod]

lemma cubePolynomialAlgebra_separatesPoints :
    ((cubePolynomialAlgebra (I := I)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨fun z => (z i : ℝ), ?_, ?_⟩
  · refine ⟨(cubeCoordinate i).toContinuousMap, ?_, rfl⟩
    exact ⟨cubeCoordinate i, ⟨MvPolynomial.X i, cubePolynomialHom_X i⟩, rfl⟩
  · exact fun he => hi (Subtype.ext he)

lemma tendsto_integral_cubePolynomial_of_monomial_moments [Countable I]
    {J : Type*} {L : Filter J}
    {μ : J → ProbabilityMeasure (CompactCube I)} {ν : ProbabilityMeasure (CompactCube I)}
    (h : ∀ (s : Finset I) (a : I → ℕ),
      Tendsto (fun j => ∫ x, ∏ i ∈ s, (x i : ℝ) ^ a i ∂(μ j : Measure (CompactCube I))) L
        (𝓝 (∫ x, ∏ i ∈ s, (x i : ℝ) ^ a i ∂(ν : Measure (CompactCube I)))))
    (p : MvPolynomial I ℝ) :
    Tendsto (fun j => ∫ x, cubePolynomialHom p x ∂(μ j : Measure (CompactCube I))) L
      (𝓝 (∫ x, cubePolynomialHom p x ∂(ν : Measure (CompactCube I)))) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [cubePolynomialHom_monomial, integral_const_mul]
    exact (h d.support d).const_mul r
  | add p q hp hq =>
    have heq (ρ : ProbabilityMeasure (CompactCube I)) :
        (∫ x, cubePolynomialHom (p+q) x ∂(ρ : Measure (CompactCube I))) =
          (∫ x, cubePolynomialHom p x ∂(ρ : Measure (CompactCube I))) +
            (∫ x, cubePolynomialHom q x ∂(ρ : Measure (CompactCube I))) := by
      rw [map_add]
      exact integral_add ((cubePolynomialHom p).integrable ρ) ((cubePolynomialHom q).integrable ρ)
    simpa only [heq] using hp.add hq

/-- On a countable compact cube, convergence of all finite mixed monomial moments
implies weak convergence. Compactness supplies tightness; it is not a hypothesis. -/
theorem probabilityMeasure_tendsto_cube_of_monomial_moments [Countable I]
    {J : Type*} {L : Filter J}
    {μ : J → ProbabilityMeasure (CompactCube I)} {ν : ProbabilityMeasure (CompactCube I)}
    (h : ∀ (s : Finset I) (a : I → ℕ),
      Tendsto (fun j => ∫ x, ∏ i ∈ s, (x i : ℝ) ^ a i ∂(μ j : Measure (CompactCube I))) L
        (𝓝 (∫ x, ∏ i ∈ s, (x i : ℝ) ^ a i ∂(ν : Measure (CompactCube I))))) :
    Tendsto μ L (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (A := cubePolynomialAlgebra) IsTightMeasureSet.of_compactSpace
    cubePolynomialAlgebra_separatesPoints
  rintro f ⟨p, rfl⟩
  exact tendsto_integral_cubePolynomial_of_monomial_moments h p

end WP.Probability
