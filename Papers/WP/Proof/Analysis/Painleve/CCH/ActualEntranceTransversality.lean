import Papers.WP.Proof.Analysis.Painleve.CCH.LogEntranceProfileGeometry

/-! Transversality of the unchanged original profile at the fixed actual
entrance center, and a fixed smaller disk for the same window family. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceSequence
open Set Filter Complex Metric
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open scoped Topology

def entranceSlope : ℂ := (4 * I) / (Real.sqrt 3 : ℂ)

lemma entranceSlope_ne_zero : entranceSlope ≠ 0 := by
  unfold entranceSlope
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

lemma entranceSlope_sq : entranceSlope ^ 2 = -16 / 3 := by
  unfold entranceSlope
  rw [div_pow, mul_pow, I_sq]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hs]
  norm_num

lemma original_profile_center : windowProfile entryCenter = -4 := by
  rw [windowProfile, windowPhase_at_center]
  have hq : entryTargetPhase ≠ 12 := phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  unfold entranceProfile
  field_simp [sub_ne_zero.mpr hq]
  have hs3 := congrArg (fun x : ℝ => x * Real.sqrt 3)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  apply Complex.ext <;> simp [entryTargetPhase, Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs3]

lemma original_profile_center_jet : windowProfileJet entryCenter = entranceSlope := by
  rw [windowProfileJet, windowPhase_at_center]
  have hq : entryTargetPhase ≠ 12 := phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold entranceProfileD1 entranceSlope
  field_simp [sub_ne_zero.mpr hq, hs]
  have hs3 := congrArg (fun x : ℝ => x * Real.sqrt 3)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  apply Complex.ext <;> simp [entryTargetPhase, Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs3]

lemma windowProfileJet_continuousAt_center : ContinuousAt windowProfileJet entryCenter := by
  have hp : AnalyticAt ℂ windowPhase entryCenter := by unfold windowPhase; fun_prop
  have hq : windowPhase entryCenter ≠ 12 := by
    rw [windowPhase_at_center]
    exact phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  have hd : ContinuousAt (fun w => entranceProfileD1 (windowPhase w)) entryCenter :=
    (entranceProfileD1_hasDerivAt hq).continuousAt.comp hp.continuousAt
  exact hp.continuousAt.neg.mul hd

/-- The disk is shrunk once, inside the original supplied radius; it
is not replaced by a radius depending on n or on the selected root. -/
theorem fixed_transverse_disk (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ w ∈ closedBall entryCenter r,
      ‖windowProfileJet w - entranceSlope‖ ≤ ‖entranceSlope‖ / 4 := by
  have hc : 0 < ‖entranceSlope‖ / 4 := by positivity [norm_pos_iff.mpr entranceSlope_ne_zero]
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp
    windowProfileJet_continuousAt_center (‖entranceSlope‖ / 4) hc
  let r := min δ (η / 2)
  have hr : 0 < r := lt_min hδ (by positivity)
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  intro w hw
  have hwη : dist w entryCenter < η :=
    (mem_closedBall.mp hw).trans_lt ((min_le_right δ (η / 2)).trans_lt (by linarith))
  have hh := hηb hwη
  rw [original_profile_center_jet, dist_eq_norm] at hh
  exact hh.le

end WP.Analysis.PainleveEntranceSequence
