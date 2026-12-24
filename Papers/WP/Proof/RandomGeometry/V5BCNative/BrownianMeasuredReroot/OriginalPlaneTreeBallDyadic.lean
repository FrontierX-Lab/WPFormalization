import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallLimit

/-! Summable dyadic volume estimates for every subsequential triple limit. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

private theorem growth (j : ℕ) :
    ((2 : ℝ) ^ j) ^ 7 ≤ factor ^ (292820 * (j + 1)) - 1 := by
  have h : 2 ≤ factor ^ 29282 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 29282 by norm_num) 29282
    unfold factor
    convert hb using 1
    norm_num
  have h' : (2 : ℝ) ^ (j * 7 + 1) ≤ factor ^ (292820 * (j + 1)) := by
    apply (pow_le_pow_left₀ (by norm_num) h _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ factor_gt.le (by omega)
  rw [pow_succ, pow_mul] at h'
  have hh : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 7 :=
    one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [hh, h']

def ballRadius (j : ℕ) : ℝ := 1 / (16 * (2 : ℝ) ^ j)

def ballVolume (j : ℕ) : ℝ := 1171280 * (j + 1 : ℝ) / ((2 : ℝ) ^ j) ^ 4

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

theorem heavy_dyadic (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) (j : ℕ) :
    (μ : Measure Triple).real (heavy (ballRadius j) (ballVolume j)) ≤
      72 * (1 / 2 : ℝ) ^ j := by
  have h := heavy_limit hφ hμ (show 0 < 2 ^ j by positivity)
    (show 0 < 292820 * (j + 1) by positivity)
  push_cast at h
  rw [ballRadius, ballVolume,
    show 1171280 * ((j : ℝ) + 1) = 4 * (292820 * ((j : ℝ) + 1)) by ring]
  refine h.trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (growth j)).trans ?_
  rw [div_pow, one_pow]
  exact le_of_eq (by field_simp)

theorem ae_ball_volume (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ᶠ j in atTop, ∀ x : I,
      (volume : Measure I).real {y | w.2 (x, y) < ballRadius j} ≤ ballVolume j := by
  let S (j : ℕ) := heavy (ballRadius j) (ballVolume j)
  have hs : Summable fun j : ℕ => 72 * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 72
  have hsum : (∑' j, μ.toMeasure (S j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
      (heavy_dyadic hφ hμ j)
  filter_upwards [ae_eventually_notMem hsum] with w hw
  filter_upwards [hw] with j hj
  intro x
  exact le_of_not_gt (fun h => hj ⟨x, h⟩)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
