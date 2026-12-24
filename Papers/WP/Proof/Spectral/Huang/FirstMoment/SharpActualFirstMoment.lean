import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpFirstMomentScalars

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
  MeasureTheory Polynomial Real Set

/-- The exact constant in source(6.5), not an unspecified enlargement. -/
def firstMomentConstant (b : HuangBump) (I bf : ℝ) : ℝ :=
  1 + 6 * huangMultiplierA b + 6 * Real.pi * I + bf

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- Own sharp expectation estimate. The only expected-value premise is the
source's stated base orbital error; no trace moment estimate is assumed. -/
theorem sharp_first_moment (b : HuangBump) (d : HuangPolynomialData G H A b)
    (I bf : ℝ) (hI : 0 ≤ I) (hbf : 0 ≤ bf)
    (hid : |identityTerm b 1| ≤ I)
    (hpar : ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 d.length Q| ≤ bf * (Q : ℝ))
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hng : n ≤ g) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ)) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) := by
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hfull := full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ 1 hdeg
  refine ⟨hfull.1, ?_⟩
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hngR : (n : ℝ) ≤ g := by exact_mod_cast hng
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hL0 : 0 ≤ d.length := by linarith [d.length_ge_one]
  have hY := truncationHeight_ge_one d.length Q hL0
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q) hY
  have harea6 : surfaceArea g n - (n : ℝ) / truncationHeight d.length Q ≤
      6 * Real.pi * (g : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hngR (by positivity : 0 ≤ 2 * Real.pi)]
  have hi : (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b 1 ≤
      6 * Real.pi * (g : ℝ) * I := by
    calc
      _ ≤ |surfaceArea g n - (n : ℝ) / truncationHeight d.length Q| * |identityTerm b 1| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (6 * Real.pi * (g : ℝ)) * I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul harea6 hid (abs_nonneg _) (by positivity)
  have hp : (n : ℝ) * parabolicTerm b 1 d.length Q ≤ (n : ℝ) * bf * Q := by
    have hh := (le_abs_self (parabolicTerm b 1 d.length Q)).trans (hpar Q hQ)
    nlinarith [mul_le_mul_of_nonneg_left hh hn0]
  have hQL : d.length ≤ (Q : ℝ) * d.length := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have ht := d.convolution_tests 1 (by omega)
  simp only [Nat.cast_one, one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    d.length ((Q : ℝ) * d.length) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) = huangConvolutionTest b 1 := by
    simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
  have horb : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))) ((Q : ℝ) * d.length) ≤
      6 * huangMultiplierA b + (g : ℝ) := by
    rw [hf, ← hcut]
    linarith [(abs_le.mp hbase).2, (le_abs_self (huangLeadingOrbital (huangConvolutionTest b 1))).trans
      (leading_base_bound b)]
  let T := (g : ℝ) + (n : ℝ) * Q
  have hb := linear_degree_budget g n Q hg hQ
  have ha0 : 0 ≤ huangMultiplierA b := by linarith [d.multiplier_gt_one]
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

end WP.V5.Spectral.SharpFirstMoment
