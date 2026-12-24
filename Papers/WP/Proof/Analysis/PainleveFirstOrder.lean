import Papers.WP.Proof.Analysis.PainleveFirstOrderBound
import Papers.WP.Proof.Analysis.GammaConvolutionBound
import Papers.WP.Proof.Analysis.DiscreteFirstCorrection

/-! First correction for the actual rational Painlevé coefficients, deduced
from their exact recurrence and the registered leading estimate. The leading
Stokes normalization remains an explicit, strictly weaker input here. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

/-- Gamma log-convexity bounds the interior convolution by a cubic error. -/
theorem painleveInteriorError_cubic (M : ℝ) (hMpos : 0 ≤ M)
    (hM : ∀ n, |External.normalizedZeroInstanton n| ≤ M) (n : ℕ) (hn : 4 ≤ n) :
    |painleveInteriorError n| ≤
      (M^2 / (2 * painleveNormalizationScale) * Real.Gamma (7 / 2)) / (n : ℝ)^3 :=
  painleveInteriorError_abs_le_of_gamma_convolution M hMpos hM n hn
    (gammaConvolution_interior_sum_le n hn)

/-- The original leading bound and the actual coefficient recurrence imply the
precise first correction with a uniform quadratic error. This theorem does not
assume a first-correction limit or any equivalent strengthened asymptotic. -/
theorem painleve_first_correction_error_of_leading
    (hlead : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      |External.normalizedZeroInstanton n - 1| ≤ K / (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      |External.normalizedZeroInstanton g -
        (1 - 1 / (8 * (2 * (g : ℝ) - 3 / 2)))| ≤ C / (g : ℝ)^2 := by
  obtain ⟨K, hK, N, hN, hlead⟩ := hlead
  have hlim : Tendsto External.normalizedZeroInstanton atTop (𝓝 1) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.norm_eq_abs] using hlead n hn
  obtain ⟨M, hM, hMb⟩ := normalizedZeroInstanton_bounded_of_tendsto hlim
  have ht := painleve_normalization_pos
  let E := M^2 / (2 * painleveNormalizationScale) * Real.Gamma (7 / 2)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (div_nonneg (sq_nonneg M) (by positivity))
      (Real.Gamma_pos_of_pos (by norm_num)).le
  refine ⟨2 * (E + K + 2) + 1, by positivity, max N 4, by omega, ?_⟩
  apply firstCorrection_of_leading_of_cubic_difference
    External.normalizedZeroInstanton K E (max N 4) hK.le hE (by omega)
  · intro n hn
    exact hlead n (le_trans (le_max_left N 4) hn)
  · intro n hn
    rw [normalizedZeroInstanton_difference n (by omega), add_sub_cancel_left]
    exact painleveInteriorError_cubic M hM.le hMb n (by omega)

end WP.Analysis
