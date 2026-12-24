import Papers.WP.Proof.Spectral.Huang.OddScalar

/-! A uniform lower estimate before taking the genus and cusp limits. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.OriginalDetector

open WP.External CriticalCountProof CriticalMeanProof NormalSourceMean DetectorProof
open Set Filter MeasureTheory Real Polynomial
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

/-- A signed inequality on individual surfaces. The cusp count can depend on
the point and need not be a measurable function of it. -/
def PointwiseOddTrace (L : ℝ) : Prop :=
  ∀ (g n Q : ℕ), 3 ≤ g → Odd n → n ≤ g → 1 ≤ Q → Q^2 ≤ g →
    ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
    (∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x) →
    ∀ X : G.Moduli g n (fun _ => 0), ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2*g + (n : ℝ) ∧
      0 ≤ (surfaceArea g n - r / truncationHeight L Q) * identityTerm b p +
        r * parabolicTerm b p L Q +
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L) -
        (1 - r / (surfaceArea g n * truncationHeight L Q)) *
          (Polynomial.X*p).eval (huangMultiplierA b)

include A in
theorem odd_integrated_budget (ht : PointwiseOddTrace G H b d.length) :
    ∃ K : ℝ, ∀ (ξ : ℝ → ℝ), ExceptionalTest ξ →
      ∀ (g n Q : ℕ), 3 ≤ g → Odd n → n ≤ g → 1 ≤ Q → Q^2 ≤ g →
        IsProbabilityMeasure (wpProbability G g n) →
        ∀ (p : Polynomial ℝ) (δ Z : ℝ), 0 ≤ δ →
          (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z →
          (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - ξ x| ≤ δ) →
          (∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X*p).eval x) →
          -(K * (g : ℝ)^2 * δ + huangMultiplierA b * Z / truncationHeight d.length Q) ≤
            huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X*p))
              ((Q : ℝ) * d.length) - huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p)) := by
  obtain ⟨I, J, M, hI, hJ, hM, hb⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  let K := 6 * π * I + 3 * J + M
  refine ⟨K, ?_⟩
  intro ξ hξ g n Q hg hn hng hQ hQg hprob p δ Z hδ hdeg hz happrox hpos
  letI := hprob
  let f := huangPolynomialTest b (Polynomial.X*p)
  let T := (Q : ℝ) * d.length
  have ha := zero_le_one.trans d.multiplier_gt_one.le
  have hnrm := realPolynomialNorm_le_approx b d.multiplier_gt_one.le ξ hξ p δ happrox
  have hi := hb Q p hQ hdeg
  have hY := truncationHeight_ge_one d.length Q (zero_le_one.trans d.length_ge_one)
  have he : |(Polynomial.X*p).eval (huangMultiplierA b)| ≤ huangMultiplierA b * Z := by
    rw [eval_mul, eval_X, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hz.2 _ ⟨ha, le_rfl⟩) ha
  have hf := polynomial_test_admissible b d.length d.bound (zero_le_one.trans d.length_ge_one)
    d.bound_nonneg d.convolution_tests (Polynomial.X*p) Q hdeg
  let C := -(K * (g : ℝ)^2 * δ + huangMultiplierA b * Z / truncationHeight d.length Q)
  have hpoint (X : G.Moduli g n (fun _ => 0)) :
      C + huangLeadingOrbital f ≤ huangPrimitiveOrbital H X f T := by
    obtain ⟨r, hr, hr', hx⟩ := ht g n Q hg hn hng hQ hQg p hdeg hpos X
    exact le_sub_iff_add_le.mp (odd_trace_budget hg hng hQg hr hr' hY hI hJ hM hδ
      (hi.1.trans (mul_le_mul_of_nonneg_left hnrm hI))
      (hi.2.1.trans (mul_le_mul_of_nonneg_left hnrm (by positivity)))
      (hi.2.2.trans (mul_le_mul_of_nonneg_left hnrm hM)) he hx)
  rw [le_sub_iff_add_le]
  have h :=
    (integral_mono (integrable_const (C + huangLeadingOrbital f))
      (A.orbital_integrable g n hg f T _ hf) hpoint)
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end WP.V5.Spectral.OriginalDetector
