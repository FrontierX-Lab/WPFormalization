import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.ActualMoment

/-! All polynomial moments of the actual stationary spine label increment. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.StationaryLabelL2
open Common StationaryLabelPair StationaryLabelMean

private theorem log_sin_abs_pow_half_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => |Real.log (Real.sin x)| ^ k) volume 0 (Real.pi / 2) := by
  let ε : ℝ := 1 / (2 * ((k : ℝ) + 1))
  let r : ℝ := -ε * k
  let c : ℝ := 2 / Real.pi
  have hε : 0 < ε := by unfold ε; positivity
  have hc : 0 < c := by unfold c; positivity
  have hr : -1 < r := by
    have hp : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    dsimp [r, ε]
    rw [neg_mul, neg_lt_neg_iff, one_div, ← div_eq_inv_mul, div_lt_iff₀ hp]
    nlinarith
  have hr0 : r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (Nat.cast_nonneg k)
  have hp : 0 ≤ Real.pi / 2 := by positivity
  have hb : IntervalIntegrable (fun x : ℝ => ((1 / ε) ^ k * c ^ r) * x ^ r)
      volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul _
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp hb).mono'
    (((Real.measurable_log.comp Real.continuous_sin.measurable).abs).pow_const k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsin : c * x ≤ Real.sin x := Real.mul_le_sin hx.1.le hx.2
  have hlog := Real.log_le_rpow_div (inv_nonneg.mpr hs.le) hε
  rw [Real.log_inv, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le] at hlog
  have hpow : |Real.log (Real.sin x)| ^ k ≤ ((1 / ε) * (Real.sin x) ^ (-ε)) ^ k := by
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    rw [abs_of_nonpos (Real.log_nonpos hs.le (Real.sin_le_one x))]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hlog
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ ((1 / ε) * (Real.sin x) ^ (-ε)) ^ k := hpow
    _ = (1 / ε) ^ k * (Real.sin x) ^ r := by
      rw [mul_pow, Real.rpow_mul_natCast hs.le]
    _ ≤ (1 / ε) ^ k * (c * x) ^ r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hc hx.1) hsin hr0)
        (by positivity)
    _ = ((1 / ε) ^ k * c ^ r) * x ^ r := by
      rw [Real.mul_rpow hc.le hx.1.le, mul_assoc]

private theorem log_sin_abs_pow_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => |Real.log (Real.sin x)| ^ k) volume 0 Real.pi := by
  have hl := log_sin_abs_pow_half_integrable k
  have hr := hl.comp_sub_left Real.pi
  simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at hr
  exact hl.trans hr.symm

private theorem actual_log_sin_first_abs_pow_integrable (k : ℕ) :
    Integrable (fun ab : ℝ × ℝ => |Real.log (Real.sin ab.1)| ^ k) stationaryLabelLaw := by
  have hi : IntegrableOn (fun a : ℝ => |Real.log (Real.sin a)| ^ k) (Icc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mp (log_sin_abs_pow_integrable k)
  have hp : Integrable (fun ab : ℝ × ℝ => |Real.log (Real.sin ab.1)| ^ k)
      (volume.restrict pairBox) := by
    rw [pairBox, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hi.comp_fst _
  obtain ⟨D, _, hdom⟩ := actual_pair_box_domination
  exact (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom

private theorem two_mul_sub_abs_pow_le (x y : ℝ) (k : ℕ) :
    |2 * (x - y)| ^ k ≤ (4 : ℝ) ^ k * (|x| ^ k + |y| ^ k) := by
  have habs : |2 * (x - y)| ≤ 4 * max |x| |y| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sub x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have hpow : (max |x| |y|) ^ k ≤ |x| ^ k + |y| ^ k := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (4 * max |x| |y|) ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k
    _ = (4 : ℝ) ^ k * (max |x| |y|) ^ k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem actual_pair_increment_abs_pow_integrable (k : ℕ) :
    Integrable (fun ab : ℝ × ℝ => |leftLabelIncrement ab.1 ab.2| ^ k) stationaryLabelLaw := by
  have hx := actual_log_sin_first_abs_pow_integrable k
  have hy := actual_pair_reflection.integrable_comp_of_integrable hx
  have hd := (hx.add hy).const_mul ((4 : ℝ) ^ k)
  refine hd.mono' (measurable_pair_increment.abs.pow_const k).aestronglyMeasurable ?_
  filter_upwards [actual_increment_log_difference_ae] with ab hab
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), hab]
  exact two_mul_sub_abs_pow_le _ _ k

/-- The absolute moments are for the original full stationary marked step,
including its side tree. No moment hypothesis is imposed on the source. -/
theorem actual_full_step_increment_abs_pow_integrable (k : ℕ) :
    Integrable (fun s => |stepLabelIncrement s| ^ k) stationaryStepLaw := by
  have hp := (integrable_map_measure (measurable_pair_increment.abs.pow_const k).aestronglyMeasurable
    measurable_labelPair.aemeasurable).mp (actual_pair_increment_abs_pow_integrable k)
  exact hp.congr (Filter.Eventually.of_forall (fun s => by
    change |leftLabelIncrement (labelPair s).1 (labelPair s).2| ^ k = |stepLabelIncrement s| ^ k
    rw [actual_step_increment_pair]))

/-- The original stationary increment has zero mean and all polynomial moments. -/
theorem actual_stationary_increment_moments :
    (∫ s, stepLabelIncrement s ∂stationaryStepLaw) = 0 ∧
      ∀ k : ℕ, Integrable (fun s => |stepLabelIncrement s| ^ k) stationaryStepLaw :=
  ⟨actual_full_step_increment_centered.2, actual_full_step_increment_abs_pow_integrable⟩

end WP.V5.Brownian.BC.StationaryLabelL2
