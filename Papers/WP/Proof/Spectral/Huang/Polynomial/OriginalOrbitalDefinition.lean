import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalFourierPolynomial
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialCoefficientLinear
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Quadratic

/-! Definition J.1 on the original orbital expectation and the actual
inverse-genus coefficients, with the full oriented funnel term. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w

namespace WP.V5.Spectral.CriticalCountProof

open WP WP.External WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open NativeFullAssembly CriticalMeanProof
open WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory Polynomial

set_option maxHeartbeats 0 in
-- The proof assembles the original three linear coefficients and the full funnel integral.
/-- The actual expectation coefficients in J.1 are linear independently of
the support and truncation. Their quadratic coefficient is the integral
over the original full oriented funnel orbital functional. -/
theorem original_orbital_coefficients_J1 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    ∃ C : ℕ, 8 ≤ C ∧ OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C ∧
      ∃ (K : ℕ → ℕ → HuangTestSpace →ₗ[ℝ] ℝ) (Ω Λ₀ Λ₁ Λ₂ : HuangTestSpace →ₗ[ℝ] ℝ),
        (∀ (n j : ℕ) (f : HuangTestSpace), 1 ≤ j →
          K n j f = huangCanonicalCoefficients G H A j n f) ∧
        (∀ f : HuangTestSpace, Ω f = huangLeadingOrbital f) ∧
        (∀ (n : ℕ) (f : HuangTestSpace), K n 1 f =
          Λ₀ f + (n : ℝ) * Λ₁ f + (Nat.choose n 2 : ℝ) * Λ₂ f) ∧
        (∀ (f : HuangTestSpace) (T M : ℝ), HuangTest f T M →
          Λ₂ f = ∫ s in Ioi 0,
            (Real.sinh (s / 2) / (4 * Real.pi ^ 2)) * OrientedFunnel.physicalOrientedOrbital f s) ∧
        ∀ b : HuangBump,
          ∃ L M : ℝ, 1 ≤ L ∧ 0 ≤ M ∧ M = (⨆ x : ℝ, |huangBumpConvolution b x|) ∧
            1 < huangMultiplierA b ∧
            (∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) M) ∧
            ∀ (p : Polynomial ℝ) (Q : ℕ), p.natDegree ≤ Q → p.coeff 0 = 0 →
              HuangTest (huangPolynomialTest b p) ((Q : ℝ) * L)
                ((∑ j ∈ p.support, |p.coeff j|) * M) ∧
              ∀ z : ℂ, huangSourceFourierComplex (huangPolynomialTest b p) z =
                p.eval₂ (algebraMap ℝ ℂ)
                  (huangSourceFourierComplex (huangBumpConvolution b) z) := by
  obtain ⟨C, hC, hExp⟩ := Classical.actual_source_orbital_expansion G H A B W D
  let K (n j : ℕ) : HuangTestSpace →ₗ[ℝ] ℝ :=
    orbitalCoefficientLinear G H A (huangCanonicalCoefficients G H A) C n hExp j
  let Ω := K 0 0
  let Λ₀ : HuangTestSpace →ₗ[ℝ] ℝ := (3 : ℝ) • K 1 1 - (3 : ℝ) • K 2 1 + K 3 1
  let Λ₁ : HuangTestSpace →ₗ[ℝ] ℝ := (3 : ℝ) • K 2 1 - (2 : ℝ) • K 1 1 - K 3 1
  let Λ₂ : HuangTestSpace →ₗ[ℝ] ℝ := K 3 1 - (2 : ℝ) • K 2 1 + K 1 1
  have hK (n j : ℕ) (f : HuangTestSpace) (hj : 1 ≤ j) :
      K n j f = huangCanonicalCoefficients G H A j n f :=
    orbitalCoefficientLinear_apply G H A _ C n hExp j hj f
  have h₀ (f : HuangTestSpace) : Λ₀ f = correctionW0 G H A f := by
    simp only [Λ₀, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hK _ _ _ le_rfl, correctionW0, firstCorrection]
  have h₁ (f : HuangTestSpace) : Λ₁ f = correctionW1 G H A f := by
    simp only [Λ₁, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hK _ _ _ le_rfl, correctionW1, firstCorrection]
  have h₂ (f : HuangTestSpace) : Λ₂ f = correctionW2 G H A f := by
    simp only [Λ₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hK _ _ _ le_rfl, correctionW2, firstCorrection]
  refine ⟨C, hC, hExp, K, Ω, Λ₀, Λ₁, Λ₂, hK, fun _ => rfl, ?_, ?_, ?_⟩
  · intro n f
    rw [hK _ _ _ le_rfl, h₀, h₁, h₂]
    exact ActualMeanCorrection.actual_source_first_correction_quadratic G H A B W D n f
  · intro f T M hf
    rw [h₂]
    exact OrientedFunnel.source_correction_w2_full_oriented_orbital G H A B W D BG J PC f T M hf
  · intro b
    obtain ⟨L, hL, hM, h⟩ := huang_original_convolution_bounds b
    let M : ℝ := ⨆ x : ℝ, |huangBumpConvolution b x|
    refine ⟨L, M, hL, hM, rfl, bump_multiplier_gt_one b, h, ?_⟩
    intro p Q hQ hp
    exact ⟨polynomial_test_admissible b L M (zero_le_one.trans hL) hM h p Q hQ,
      huang_original_polynomial_fourier b p hp⟩

set_option maxHeartbeats 0 in
-- The readout relates two coefficient systems on the same admissible polynomial space.
/-- Literal polynomial coefficient readout of (J.4)–(J.5), with one test
in the actual linear space and the standard inverse-genus index shift. -/
theorem original_polynomial_coefficients_J4_J5 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (L M : ℝ)
    (ht : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) M)
    (n : ℕ) (p : Polynomial ℝ) :
    ∃ C : ℕ, ∃ E : OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C,
      let ω := polynomialCoefficientLinear G H A (huangCanonicalCoefficients G H A) C n E b L M ht
      let f := polynomialTestInSpace b L M ht p
      ω 1 p = huangLeadingOrbital (huangPolynomialTest b p) ∧
      (∀ j : ℕ, 2 ≤ j → ω j p =
        huangCanonicalCoefficients G H A (j - 1) n (huangPolynomialTest b p)) ∧
      ω 2 p = correctionW0 G H A f + (n : ℝ) * correctionW1 G H A f +
        (Nat.choose n 2 : ℝ) * correctionW2 G H A f := by
  obtain ⟨C, _, E⟩ := Classical.actual_source_orbital_expansion G H A B W D
  refine ⟨C, E, polynomialCoefficientLinear_one G H A _ C n E b L M ht p, ?_, ?_⟩
  · intro j hj
    exact polynomialCoefficientLinear_apply G H A _ C n E b L M ht j hj p
  · change orbitalCoefficientLinear G H A _ C n E (2 - 1)
      (polynomialTestInSpace b L M ht p) = _
    rw [orbitalCoefficientLinear_apply G H A _ C n E (2 - 1) (by norm_num)]
    exact ActualMeanCorrection.actual_source_first_correction_quadratic G H A B W D n _

end WP.V5.Spectral.CriticalCountProof
