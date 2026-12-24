import Papers.WP.Proof.Spectral.Huang.Sublinear.FirstMoment
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveSupportLength
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelIdentityBound

/-! Lemma S.7 at the given support length. The compression and all orbital
cutoffs use that same length, including when it lies strictly below one. -/

noncomputable section
set_option autoImplicit false

universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP WP.External Real MeasureTheory Polynomial Set
open CriticalMeanProof DetectorProof CriticalCountProof SharpFirstMoment PositiveBudgets

section

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (b : HuangBump) (L Z : ℝ) (hL : 0 < L) (hZ : 0 ≤ Z)
    (htests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z)

set_option maxHeartbeats 2000000 in
-- Verify the full trace at the supplied support length and degree.
include hL hZ htests in
private theorem support_trace_expectation
    (g n Q : ℕ) (hg : 3 ≤ g) [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p L)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q p L ∂wpProbability G g n) =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p L Q +
      huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) := by
  have ht := polynomial_test_admissible b L Z hL.le hZ htests (Polynomial.X * p) Q hdeg
  have ho := A.orbital_integrable g n hg _ _ _ ht
  have he (X : G.Moduli g n (fun _ => 0)) :
      actualTrace A B W g n (by unfold Stable; omega) X b Q p L =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p L Q +
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) :=
    WP.V5.AmbientSpectral.actual_original_geometric_trace A.ambient B W g n
      (by unfold Stable; omega) X b L Z hL.le hZ htests Q p hdeg
  simp_rw [he]
  refine ⟨(integrable_const _).add ho, ?_⟩
  rw [integral_add (integrable_const _) ho, integral_const, probReal_univ, one_smul]
  rfl

set_option maxHeartbeats 2000000 in
-- Verify the full trace at the supplied support length and degree.
include hL hZ htests in
private theorem support_trace_bound
    (I bf : ℝ) (hI : 0 ≤ I) (hbf : 0 ≤ bf)
    (hid : |identityTerm b 1| ≤ I)
    (hpar : ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ))
    (g n Q : ℕ) (hg : 3 ≤ g) (hng : n ≤ g) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ)) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) := by
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hfull := support_trace_expectation G H A B W b L Z hL hZ htests g n Q hg 1 hdeg
  refine ⟨hfull.1, ?_⟩
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hngR : (n : ℝ) ≤ g := by exact_mod_cast hng
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hL0 := hL.le
  have hY := truncationHeight_ge_one L Q hL0
  have harea := removed_area_source_bound g n hg (truncationHeight L Q) hY
  have harea6 : surfaceArea g n - (n : ℝ) / truncationHeight L Q ≤
      6 * Real.pi * (g : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hngR (by positivity : 0 ≤ 2 * Real.pi)]
  have hi : (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b 1 ≤
      6 * Real.pi * (g : ℝ) * I := by
    calc
      _ ≤ |surfaceArea g n - (n : ℝ) / truncationHeight L Q| * |identityTerm b 1| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (6 * Real.pi * (g : ℝ)) * I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul harea6 hid (abs_nonneg _) (by positivity)
  have hp : (n : ℝ) * parabolicTerm b 1 L Q ≤ (n : ℝ) * bf * Q := by
    have hh := (le_abs_self (parabolicTerm b 1 L Q)).trans (hpar Q hQ)
    nlinarith [mul_le_mul_of_nonneg_left hh hn0]
  have hQL : L ≤ (Q : ℝ) * L := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact le_mul_of_one_le_left hL0 hQ1
  have ht := htests 1 (by omega)
  simp only [Nat.cast_one, one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    L ((Q : ℝ) * L) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) =
      huangConvolutionTest b 1 := by
    simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
  have horb : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))) ((Q : ℝ) * L) ≤
      6 * huangMultiplierA b + (g : ℝ) := by
    rw [hf, ← hcut]
    linarith [(abs_le.mp hbase).2,
      (le_abs_self (huangLeadingOrbital (huangConvolutionTest b 1))).trans
      (leading_base_bound b)]
  let T := (g : ℝ) + (n : ℝ) * Q
  have hb := linear_degree_budget g n Q hg hQ
  have ha0 : 0 ≤ huangMultiplierA b := by linarith [bump_multiplier_gt_one b]
  have h1 : 6 * Real.pi * (g : ℝ) * I ≤ (6 * Real.pi * I) * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.1 (by positivity : 0 ≤ 6 * Real.pi * I)]
  have h2 : (n : ℝ) * bf * Q ≤ bf * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2 hbf]
  have h3 : 6 * huangMultiplierA b ≤ (6 * huangMultiplierA b) * T := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 6 * huangMultiplierA b by positivity))
  rw [hfull.2]
  dsimp only [firstMomentConstant]
  change _ ≤ (1 + 6 * huangMultiplierA b + 6 * Real.pi * I + bf) * T
  nlinarith [hb.2.1]

end

set_option maxHeartbeats 3000000 in
-- The orbital remainder and the compression use a common uniform threshold.
/-- Lemma S.7 at the linear genus threshold, including the base orbital
error, the sharp nonnegative trace bound, and polynomial trace integrability. -/
theorem sublinear_sharp_first_moment_at_support {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry.{u, v, w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L) :
    ∃ C I bf : ℝ, ∃ n₀ : ℕ, 1 ≤ C ∧ 0 ≤ I ∧ 0 ≤ bf ∧ 2 ≤ n₀ ∧
      (∀ q : Polynomial ℝ, |identityTerm b q| ≤ I * realPolynomialNorm q) ∧
      (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ)) ∧
      ∀ (g n : ℕ), n₀ ≤ n → C * (n + 1 : ℝ) ≤ (g : ℝ) →
        ∃ hg : 3 ≤ g,
          |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
            huangLeadingOrbital (huangConvolutionTest b 1)| ≤
              C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ∧
          C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ (g : ℝ) ∧
          ∀ Q : ℕ, 1 ≤ Q →
            (∫ X, actualTrace A Bsrc Wsrc g n (by unfold Stable; omega) X b Q 1 L
              ∂wpProbability G g n) ≤
                SharpFirstMoment.firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) ∧
            ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
              Integrable (fun X => actualTrace A Bsrc Wsrc g n (by unfold Stable; omega) X b Q p L)
                (wpProbability G g n) := by
  obtain ⟨K, n₀, _hK, hn₀, horb⟩ := sublinear_actual_orbital_remainder G H A Bsrc Wsrc Dsrc
  obtain ⟨Z, hZ, htests⟩ := convolution_bounds_at_length b L hL hsupp
  obtain ⟨I, hI, hscalar⟩ := ActualTraceDeterministic.original_abel_identity_bound b
  obtain ⟨bf, hbf, hpar⟩ := base_parabolic_at_length b L hL
  let ρ := huangOrder 0 L
  let F : ℝ := ((K * ρ : ℕ) : ℝ) ^ (K * ρ) * exp (3 * L) * Z
  let C := max 3 (max F (((K * ρ : ℕ) : ℝ) ^ K))
  have hC : 3 ≤ C := le_max_left _ _
  have hFC : F ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : ((K * ρ : ℕ) : ℝ) ^ K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, I, bf, n₀, by linarith, hI, hbf, hn₀, hscalar, hpar, ?_⟩
  intro g n hn hdom
  have hs : 1 ≤ (n + 1 : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hgen : (n + 1 : ℝ) ≤ (g : ℝ) := by
    exact (show (n + 1 : ℝ) ≤ C * (n + 1 : ℝ) by
      nlinarith [mul_nonneg (show 0 ≤ C - 1 by linarith)
        (show 0 ≤ (n + 1 : ℝ) by positivity)]).trans hdom
  have hng : n ≤ g := by exact_mod_cast (show (n : ℝ) ≤ g by linarith)
  have hg : 3 ≤ g := by
    exact_mod_cast (show (3 : ℝ) ≤ g by
      nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr hs)])
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hdom' := (mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ (n + 1 : ℝ))).trans hdom
  have hf := htests 1 le_rfl
  simp only [Nat.cast_one, one_mul] at hf
  have hh := horb g n 0 (huangConvolutionTest b 1) L Z hf hn hdom'
  simp only [huangOrbitalRemainder, Finset.Icc_eq_empty (by decide : ¬1 ≤ (0 : ℕ)),
    Finset.sum_empty, sub_zero, Nat.zero_add, pow_one] at hh
  have hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
    calc
      _ ≤ _ := hh
      _ = F * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by dsimp [F, ρ]; ring
      _ ≤ _ := by rw [mul_div_assoc]; gcongr
  have hscale : C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ (g : ℝ) := by
    apply (div_le_iff₀ hg0).mpr
    calc
      _ = (C * (n + 1 : ℝ)) * (n + 1 : ℝ) := by ring
      _ ≤ (g : ℝ) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_right hdom (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hgen hg0.le
  refine ⟨hg, hbase, hscale, ?_⟩
  intro Q hQ
  have hnpos : 1 ≤ n := by omega
  let := SharpFirstMoment.positive_cusps_probability G g n (by unfold Stable; omega) hnpos
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using hscalar 1
  have hmoment := support_trace_bound G H A Bsrc Wsrc b L Z hL hZ htests I bf hI hbf hid hpar
    g n Q hg hng hQ (hbase.trans hscale)
  refine ⟨hmoment.2, ?_⟩
  intro p hp
  exact (support_trace_expectation G H A Bsrc Wsrc b L Z hL hZ htests g n Q hg p hp).1

end WP.V5.Spectral.NormalSourceMean
