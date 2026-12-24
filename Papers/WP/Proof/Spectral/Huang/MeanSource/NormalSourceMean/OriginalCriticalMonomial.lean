import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Monomial
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialCoefficientLinear
import Papers.WP.Proof.Spectral.Huang.FirstMoment.FirstMomentComplete

/-! Original (J.37) and its unrestricted-degree first-moment application. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w
namespace WP.V5.Spectral.NormalSourceMean

open WP WP.External CriticalCountProof CriticalMeanProof SharpFirstMoment DetectorProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Filter Real MeasureTheory Polynomial Finset

set_option maxHeartbeats 0 in
-- The coefficient reindexing elaborates the original orbital and first moment sources.
/-- The literal scaled degree-q expansion for all allowed n, followed by
(J.21) and integrability for every positive-cusp source cutoff. The latter
has exactly the n≥1 domain of Lemma J.9 and no restriction relating Q to g. -/
theorem original_critical_monomial_and_first_moment_J37 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℕ, ∃ E : OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C,
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 2 ≤ K ∧ ∃ I J bf : ℝ, 0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ bf ∧
      ∀ᶠ g : ℕ in atTop, ∃ hg : 3 ≤ g,
        ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
        let ω := polynomialCoefficientLinear G H A (huangCanonicalCoefficients G H A)
          C n E b d.length d.bound d.convolution_tests
        (∀ q j : ℕ, 2 ≤ q → 1 ≤ j → j < q → (d.length + 2) * q ≤ (g : ℝ) ^ θ →
          |huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X ^ j))
            ((j : ℝ) * d.length) / (g : ℝ) -
            ∑ i ∈ Finset.Icc 1 (q - 1), ω i (Polynomial.X ^ j) / (g : ℝ) ^ i| ≤
              ((K * q : ℕ) : ℝ) ^ (K * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q) ∧
        (1 ≤ n → ∀ Q : ℕ, 1 ≤ Q →
          (Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q 1 d.length)
            (wpProbability G g n) ∧
          (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q 1 d.length
            ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
          ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
            Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p d.length)
              (wpProbability G g n) ∧
            Integrable (fun X =>
              huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
              ((Q : ℝ) * d.length)) (wpProbability G g n) ∧
            (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
                ((Q : ℝ) * d.length)| ∂wpProbability G g n) ≤ huangPolynomialNorm b p *
              (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
                (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I +
                  (n : ℝ) * J * (Q : ℝ) ^ 2)) := by
  obtain ⟨C, _, E⟩ := WP.V5.Spectral.Classical.actual_source_orbital_expansion G H A B W D
  have hM₀ : 0 < M := by linarith
  obtain ⟨θ, hθ, K, hK, hMono⟩ := critical_actual_monomial_error G H A B W D b M d.length d.bound
    hM₀ d.length_ge_one d.bound_nonneg d.convolution_tests
  have hBase := critical_actual_base_orbital_bound G H A B W D b d M hM₀
  obtain ⟨I, J, bf, hI, hJ, hbf, _, _, hMoment⟩ := sharp_first_moment_complete G H A b d
  have hSize : ∀ᶠ g : ℕ in atTop, M ^ 2 ≤ (g : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M ^ 2))
  refine ⟨C, E, θ, hθ, K, hK, I, J, bf, hI, hJ, hbf, ?_⟩
  filter_upwards [hMono, hBase, hSize, eventually_ge_atTop 3] with g hMo hBa hgSize hg
  refine ⟨hg, ?_⟩
  intro n hn
  have hG : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hsqrt : M ≤ sqrt (g : ℝ) := by
    rw [← sqrt_sq (show 0 ≤ M by linarith)]
    exact sqrt_le_sqrt hgSize
  have hng : n ≤ g := by
    have hN := hn.trans (mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (g : ℝ)))
    rw [← pow_two, sq_sqrt hG.le] at hN
    exact_mod_cast (show (n : ℝ) ≤ g by linarith)
  constructor
  · intro q j hq hj hjq hqg
    let ω := polynomialCoefficientLinear G H A (huangCanonicalCoefficients G H A)
      C n E b d.length d.bound d.convolution_tests
    let p : Polynomial ℝ := Polynomial.X ^ j
    have hsplit : (∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ i) =
        (∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ (i - 1)) / (g : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hi₁ := (Finset.mem_Icc.mp hi).1
      rw [div_div, ← pow_succ, Nat.sub_add_cancel hi₁]
    have hp : huangPolynomialTest b p = huangConvolutionTest b j := polynomialTest_X_pow b j
    have hseries := polynomial_coefficient_series G H A _ C n E b d.length d.bound
      d.convolution_tests p (q - 2) (g : ℝ)
    change (∑ i ∈ Finset.Icc 1 (q - 2 + 1), ω i p / (g : ℝ) ^ (i - 1)) = _ at hseries
    rw [show q - 2 + 1 = q - 1 by omega, hp] at hseries
    change |huangOrbitalExpectation G H g n (huangPolynomialTest b p)
      ((j : ℝ) * d.length) / (g : ℝ) -
      ∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ i| ≤ _
    rw [hsplit, hseries, hp, ← sub_div, abs_div, abs_of_pos hG]
    have he : huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
        (huangConvolutionTest b j) ((j : ℝ) * d.length) =
      |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j : ℝ) * d.length) -
        (huangLeadingOrbital (huangConvolutionTest b j) + ∑ i ∈ Finset.Icc 1 (q - 2),
          huangCanonicalCoefficients G H A i n (huangConvolutionTest b j) / (g : ℝ) ^ i)| := by
      unfold huangOrbitalRemainder
      congr 1
      ring
    rw [← he]
    refine (div_le_div_of_nonneg_right (hMo n q j hq hj hjq hn hqg) hG.le).trans_eq ?_
    have hpow : (g : ℝ) ^ q = (g : ℝ) ^ (q - 1) * g := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [hpow]
    field_simp [hG.ne']
  · intro hn₁ Q hQ
    have hb := hBa n hn
    simp only [huangOrbitalRemainder, Finset.Icc_eq_empty (by decide : ¬1 ≤ (0 : ℕ)),
      Finset.sum_empty, sub_zero] at hb
    exact hMoment B W g n Q hg hn₁ hng hQ hb

end WP.V5.Spectral.NormalSourceMean
