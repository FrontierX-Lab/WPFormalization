import Papers.WP.Proof.Spectral.Huang.Detector.FixedBumpPositive
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.Complete
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Errors
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.JetPart
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.Cutoff

/-! Upper-window localization of the weighted functional at a fixed cusp count. -/
noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.OriginalDetector

open WP.External CriticalCountProof CriticalMeanProof SmoothCertificate WeightedExtension
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open Set MeasureTheory Real Polynomial Filter
open scoped _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}
  (E : SourceWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n)

include hn in
private theorem weighted_sub (φ ψ : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    E.functional n (fun x => φ x - ψ x) = E.functional n φ - E.functional n ψ := by
  let a := huangMultiplierA b
  have ha : 0 < a := lt_trans zero_lt_one (bump_multiplier_gt_one b)
  have ht (f : ℝ → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) f) :
      Tendsto (fun i => coefficientLinear G H A b n (shiftedChebyshevTruncation a f i))
        atTop (𝓝 (E.functional n f)) := by
    simp only [coefficientLinear_apply, ← E.polynomial n hn]
    exact E.polynomial_functional_tendsto n hn _ f h _ (error_tendsto a ha f h E.order)
      (error_jets a ha.le f h E.order)
  have he := ht (fun x => φ x - ψ x) (hf.sub hg)
  simp_rw [truncation_sub a φ ψ hf.continuous hg.continuous, map_sub] at he
  exact tendsto_nhds_unique he ((ht φ hf).sub (ht ψ hg))

include hn in
private theorem weighted_norm (φ : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ) :
    |E.functional n φ| ≤ E.normConstant * (n+1:ℝ)^2 *
      compactDerivativeNorm (huangMultiplierA b) E.order φ := by
  have ha : 0 < huangMultiplierA b := lt_trans zero_lt_one (bump_multiplier_gt_one b)
  have hz := E.polynomial n hn (0 : Polynomial ℝ)
  rw [← coefficientLinear_apply G H A b n, map_zero] at hz
  simp only [Polynomial.eval_zero] at hz
  have he := E.continuity n hn φ (fun _ => 0) _ hf contDiff_const
    (by simpa only [sub_zero, SourceWeightedExtension.order] using
      norm_jetBound _ ha.le E.order φ hf)
  simpa only [hz, sub_zero, SourceWeightedExtension.order] using he

variable (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (d : HuangPolynomialData G H A b)

include W d hn in
theorem weighted_high_piece (χ : ℝ → ℝ) (hχ : ExceptionalTest χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχz : ∀ x, x ≤ 1 → χ x = 0)
    (p : Polynomial ℝ) (hp : ∀ x ∈ Icc 0 (huangMultiplierA b),
      0 ≤ x * p.eval x ∧ x * p.eval x ≤ 1) :
    |E.functional n (fun x => χ x * p.eval x)| ≤
      E.normConstant * (n+1:ℝ)^2 * compactDerivativeNorm (huangMultiplierA b) E.order χ := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x => p.eval x) := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  have hpos (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
      (hq0 : ∀ x ∈ Icc 0 (huangMultiplierA b), 1 < x → 0 ≤ q x) :
      0 ≤ E.functional n (fun x => χ x * q x) := by
    apply fixed_cusp_weighted_positive_of_polynomial_trace G H A B W b d E n hn _
      ⟨hχ.1.mul hq, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩
    intro x hx
    by_cases hl : x ≤ 1
    · rw [hχz x hl, zero_mul]
    exact mul_nonneg (hχ0 x) (hq0 x hx (lt_of_not_ge hl))
  have h₀ := hpos _ hc fun x hx hx1 =>
    nonneg_of_mul_nonneg_right (hp x hx).1 (zero_lt_one.trans hx1)
  have h₁ := hpos (fun x => 1 - p.eval x) (contDiff_const.sub hc) (by
    intro x hx hx1
    apply sub_nonneg.mpr
    exact (mul_le_mul_iff_right₀ (zero_lt_one.trans hx1)).mp
      ((hp x hx).2.trans (by simpa only [mul_one] using hx1.le)))
  simp_rw [mul_sub, mul_one] at h₁
  rw [weighted_sub E n hn _ _ hχ.1 (hχ.1.mul hc)] at h₁
  rw [abs_of_nonneg h₀]
  exact (sub_nonneg.mp h₁).trans ((le_abs_self _).trans (weighted_norm E n hn χ hχ.1))

end WP.V5.Spectral.OriginalDetector
