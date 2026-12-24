import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelLocalForcing

/-! The same actual Borel solution satisfies a localized linear Volterra
identity near its first singularity. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

lemma half_offset_norm_lt_one {p : ℂ} (hp : ‖p - 1‖ < (1 / 4 : ℝ)) :
    ‖p - 1 / 2‖ < 1 := by
  have h := half_add_small_mem_unitBall (c := 1) hp (by norm_num)
  simpa only [mem_ball, dist_zero_right, one_mul,
    show (1 / 2 : ℂ) + (p - 1) = p - 1 / 2 by ring] using h

lemma slitBorelH_convolution_localize {p : ℂ}
    (hp : ‖p‖ < 1) (hne : ‖p - 1‖ < (1 / 4 : ℝ)) :
    segmentConvolution slitBorelH slitBorelH p =
      2 * complexSegmentIntegral (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p +
        nativeBorelCentralTerm p := by
  let U : Set ℂ := ball 0 1 ∩ ball p 1
  have hcv : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have hopen : IsOpen U := isOpen_ball.inter isOpen_ball
  have hf : AnalyticOnNhd ℂ slitBorelH U :=
    slitBorelH_analytic.mono (inter_subset_left.trans unit_ball_subset_borelSlit)
  have hfr : AnalyticOnNhd ℂ (fun s => slitBorelH (p - s)) U := by
    intro s hs
    have hm : p - s ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev, sub_zero] using hs.2
    exact (slitBorelH_analytic _ (unit_ball_subset_borelSlit hm)).comp
      (analyticAt_const.sub analyticAt_id)
  have h0 : (0 : ℂ) ∈ U := by
    constructor
    · simp
    · simpa only [mem_ball, dist_zero_left] using hp
  have hpU : p ∈ U := ⟨by simpa using hp, by simp⟩
  have hh : (1 / 2 : ℂ) ∈ U := by
    constructor
    · norm_num [mem_ball, dist_zero_right, norm_div]
    · simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using half_offset_norm_lt_one hne
  have hph : p - 1 / 2 ∈ U := by
    constructor
    · simpa only [mem_ball, dist_zero_right] using half_offset_norm_lt_one hne
    · norm_num [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_div]
  rw [nativeBorelCentralTerm_eq_segment]
  exact segmentConvolution_localize hcv hopen hf hfr h0 hh hph hpU

lemma weightedPrimitive_eq_segmentIntegral (f : ℂ → ℂ) (p : ℂ) :
    p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p)) =
      complexSegmentIntegral (fun s => s * f s) 0 p := by
  unfold complexSegmentIntegral
  simp only [sub_zero, zero_add]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

/-- A genuine holomorphic forcing through the first singular point. -/
def nativeBorelLocalForcing (p : ℂ) : ℂ :=
  (196 / 1875 : ℂ) * p ^ 3 +
    complexSegmentIntegral (fun s => s * slitBorelH s) 0 (1 / 2) +
    (1 / 2 : ℂ) * nativeBorelCentralTerm p

lemma nativeBorelLocalForcing_analytic :
    AnalyticOnNhd ℂ nativeBorelLocalForcing (ball (1 : ℂ) (1 / 4)) := by
  exact ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 3)).add analyticOnNhd_const).add
    (analyticOnNhd_const.mul nativeBorelCentralTerm_analytic)

/-- No local shape of H is assumed. On the overlap with its original disk,
the nonlinear convolution becomes a linear Volterra term with actual germ
kernel `s + H(p-s)` and a forcing already analytic through p=1. -/
theorem slitBorelH_localVolterra_on_disk {p : ℂ}
    (hp : ‖p‖ < 1) (hne : ‖p - 1‖ < (1 / 4 : ℝ)) :
    (p ^ 2 - 1) * slitBorelH p = nativeBorelLocalForcing p +
      complexSegmentIntegral (fun s => (s + slitBorelH (p - s)) * slitBorelH s)
        (1 / 2) p := by
  have hpS : p ∈ borelSlit := unit_ball_subset_borelSlit (by simpa using hp)
  have hmain : (p ^ 2 - 1) * slitBorelH p =
      (196 / 1875 : ℂ) * p ^ 3 + complexSegmentIntegral (fun s => s * slitBorelH s) 0 p +
        (1 / 2 : ℂ) * segmentConvolution slitBorelH slitBorelH p := by
    rw [← weightedPrimitive_eq_segmentIntegral, slitBorelH_nativeVolterra_equation hpS]
    unfold nativeVolterraRhs
    rw [← mul_assoc, mul_inv_cancel₀ (slit_denominator_ne_zero hpS), one_mul]
  have hf : AnalyticOnNhd ℂ slitBorelH (ball (0 : ℂ) 1) :=
    slitBorelH_analytic.mono unit_ball_subset_borelSlit
  have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    norm_num [mem_ball, dist_zero_right, norm_div]
  have hpU : p ∈ ball (0 : ℂ) 1 := by simpa using hp
  have hsplit := complexSegmentIntegral_triangle (a := 0) (b := 1 / 2) (c := p) (convex_ball (0 : ℂ) 1) isOpen_ball
    (analyticOnNhd_id.mul hf) (by simp) hh hpU
  have hc1 : ContinuousOn (fun s => s * slitBorelH s) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_id.mul hf).continuousOn
  have hc2 : ContinuousOn (fun s => slitBorelH (p - s) * slitBorelH s)
      (ball (0 : ℂ) 1 ∩ ball p 1) := by
    apply ContinuousOn.mul
    · apply slitBorelH_analytic.continuousOn.comp (by fun_prop)
      intro s hs
      apply unit_ball_subset_borelSlit
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev, sub_zero] using hs.2
    · exact hf.continuousOn.mono inter_subset_left
  have hhI : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∩ ball p 1 :=
    ⟨hh, by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using half_offset_norm_lt_one hne⟩
  have hpI : p ∈ ball (0 : ℂ) 1 ∩ ball p 1 := ⟨hpU, by simp⟩
  have hadd := complexSegmentIntegral_add ((convex_ball (0 : ℂ) 1).inter (convex_ball p 1))
    (hc1.mono inter_subset_left) hc2 hhI hpI
  have he : (fun s : ℂ => s * slitBorelH s + slitBorelH (p - s) * slitBorelH s) =
      (fun s => (s + slitBorelH (p - s)) * slitBorelH s) := by funext s; ring
  rw [he] at hadd
  rw [hmain, slitBorelH_convolution_localize hp hne, ← hsplit]
  unfold nativeBorelLocalForcing
  linear_combination -hadd

end WP.Analysis.PainleveBorel
