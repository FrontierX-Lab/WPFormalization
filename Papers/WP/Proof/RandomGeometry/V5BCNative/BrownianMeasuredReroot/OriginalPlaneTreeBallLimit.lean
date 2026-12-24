import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallTransfer

/-! Weak limits of the original triples inherit quantitative upper bounds
on ball volumes, simultaneously over the centre of the ball. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

private theorem closure_lowTime {r R v : ℝ} (hr : r < R) :
    closure {z | v < lowTime r z} ⊆ {z | v < lowTime R z} := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz ((R - r) / 2) (by linarith)
  apply (show v < lowTime r w from hw).trans_le
  refine measureReal_mono ?_
  intro s hs
  have h₁ : dist (z s) (w s) ≤ dist z w := ContinuousMap.dist_apply_le_dist s
  have h₂ := pathNegativeMinimum_lipschitz.dist_le_mul z w
  rw [Real.dist_eq, abs_le] at h₁
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at h₂
  change w s + pathNegativeMinimum w < r at hs
  change z s + pathNegativeMinimum z < R
  linarith only [hs, hwz, h₁.2, h₂.2]

private theorem eventually_low {r R v c : ℝ} (hr : r < R) (hc : 0 < c)
    (hu : (unitHeadLaw : Measure C(I, ℝ)).real {z | v < lowTime R z} ≤ c) :
    ∀ᶠ n in atTop, (planeLabelPathLaw (scale (n + 1)) n : Measure C(I, ℝ)).real
      {z | v < lowTime r z} ≤ 2 * c := by
  let S := {z | v < lowTime r z}
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    original_planeLabelPathLaw_limit (isClosed_closure (s := S))
  have h' : (unitHeadLaw : Measure C(I, ℝ)) (closure S) < ENNReal.ofReal (2 * c) := by
    rw [← ofReal_measureReal (μ := (unitHeadLaw : Measure C(I, ℝ))) (s := closure S)]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨(measureReal_mono (closure_lowTime hr)).trans_lt
      (hu.trans_lt (by linarith)), by positivity⟩
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt h')] with n hn
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp
    ((measure_mono (subset_closure (s := S))).trans hn.le)

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

theorem heavy_limit_of_head
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {r v c : ℝ} (hr : 0 < r) (hv : 0 < v) (hc : 0 < c)
    (hu : (unitHeadLaw : Measure C(I, ℝ)).real {z | v / 4 < lowTime (8 * r) z} ≤ c) :
    (μ : Measure Triple).real (heavy r v) ≤ 6 * c / v := by
  have hu' := eventually_low (show 4 * r < 8 * r by linarith) hc hu
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply transfer_open hμ (heavy_open _ hv.le) (by positivity)
  apply Eventually.frequently
  filter_upwards [hφ.eventually hu',
    hφ.eventually (markScale_shift_tendsto.eventually
      (gt_mem_nhds (show 0 < r / 9 by positivity))),
    hφ.eventually (hcast.eventually (eventually_ge_atTop (2 / v)))] with n hn hs ht
  have h₁ : 2 ≤ v * ((φ n + 1 : ℕ) : ℝ) := (div_le_iff₀' hv).mp ht
  have h₂ : 2 * (r + 9 * scale (φ n + 1)) ≤ 4 * r := by linarith
  refine (planeTripleLaw_heavy hv h₁ h₂).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [hn]) hv.le

theorem heavy_limit (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) {L J : ℕ}
    (hL : 0 < L) (hJ : 0 < J) :
    (μ : Measure Triple).real (heavy (1 / (16 * L)) (4 * J / (L : ℝ) ^ 4)) ≤
      72 * (L : ℝ) ^ 6 / (factor ^ J - 1) := by
  have hfac : 0 < factor ^ J - 1 := sub_pos.mpr (one_lt_pow₀ factor_gt hJ.ne')
  have ht : (unitHeadLaw : Measure C(I, ℝ)).real
      {z | 4 * J / (L : ℝ) ^ 4 / 4 < lowTime (8 * (1 / (16 * L))) z} ≤
        48 * (L : ℝ) ^ 2 / (factor ^ J - 1) := by
    rw [show 4 * (J : ℝ) / L ^ 4 / 4 = (J : ℝ) / L ^ 4 by ring,
      show 8 * (1 / (16 * (L : ℝ))) = 1 / (2 * L) by field_simp; ring]
    exact unitHeadLaw_lowTime hL hJ
  refine (heavy_limit_of_head hφ hμ (by positivity) (by positivity) (by positivity) ht).trans ?_
  field_simp
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  nlinarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
