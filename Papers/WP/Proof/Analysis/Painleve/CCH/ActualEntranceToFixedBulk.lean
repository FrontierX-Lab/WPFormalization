import Papers.WP.Proof.Analysis.Painleve.CCH.ActualFiniteNearZeroIteration

/-! One original matching tuple supplies actual finite passage to a fixed compact bulk. -/
noncomputable section
namespace WP.Analysis.PainleveFiniteBulk
open Complex Set Filter Metric MeasureTheory
open PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open PainleveBorel PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance PainleveInitialMatching
open scoped Topology

lemma reserved_phase_of_scaled_direction (r : ℕ → ℝ) (Y : ℕ → ℂ)
    (hr : Tendsto r atTop atTop)
    (hY : Tendsto (fun n => Y n / (r n : ℂ)) atTop (𝓝 (-I))) :
    ∀ᶠ n : ℕ in atTop, |(Y n).re| ≤ (1 / 4000 : ℝ) * (-(Y n).im) := by
  have hYr := Complex.continuous_re.continuousAt.tendsto.comp hY
  have hYi := Complex.continuous_im.continuousAt.tendsto.comp hY
  have hphase := ((hYi.neg.const_mul (1 / 4000 : ℝ)).sub hYr.abs).eventually_const_lt
    (by norm_num : (0 : ℝ) < (1 / 4000) * (-(-I : ℂ).im) - |(-I : ℂ).re|)
  filter_upwards [hr.eventually_gt_atTop 0, hphase] with n hn hp
  simp only [Function.comp_def, Complex.div_ofReal_re, Complex.div_ofReal_im,
    abs_div, abs_of_pos hn] at hp
  have heq : (1 / 4000 : ℝ) * (-((Y n).im / r n)) =
      ((1 / 4000 : ℝ) * (-(Y n).im)) / r n := by ring
  rw [heq] at hp
  have hh : |(Y n).re| / r n < ((1 / 4000 : ℝ) * (-(Y n).im)) / r n := by linarith
  exact ((div_lt_div_iff_of_pos_right hn).mp hh).le

lemma scaled_norm_energy_im_limit (r : ℕ → ℝ) (Y S : ℕ → ℂ)
    (hr : Tendsto r atTop atTop)
    (hY : Tendsto (fun n => Y n / (r n : ℂ)) atTop (𝓝 (-I)))
    (hS : Tendsto (fun n => (r n : ℂ) * S n) atTop
      (𝓝 (I * secondEntranceEnergyCoefficient))) :
    Tendsto (fun n => ‖Y n‖ * (S n).im) atTop (𝓝 (72 / 5 : ℝ)) := by
  have hrp := hr.eventually_gt_atTop 0
  have hn : Tendsto (fun n => ‖Y n‖ / r n) atTop (𝓝 (1 : ℝ)) := by
    have hh := hY.norm
    have heq : ∀ᶠ n : ℕ in atTop, ‖Y n / (r n : ℂ)‖ = ‖Y n‖ / r n := by
      filter_upwards [hrp] with n hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    simpa only [norm_neg, Complex.norm_I] using hh.congr' heq
  have hi : Tendsto (fun n => r n * (S n).im) atTop (𝓝 (72 / 5 : ℝ)) := by
    have hh := Complex.continuous_im.continuousAt.tendsto.comp hS
    simpa only [Function.comp_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.I_re, Complex.I_im, one_mul, zero_add,
      secondEntranceEnergyCoefficient_coordinates.1] using hh
  have hh := hn.mul hi
  have heq : ∀ᶠ n : ℕ in atTop, (‖Y n‖ / r n) * (r n * (S n).im) = ‖Y n‖ * (S n).im := by
    filter_upwards [hrp] with n hn
    field_simp
  simpa only [one_mul] using hh.congr' heq

set_option maxHeartbeats 1000000 in
-- Every ordinary seed condition comes from the same actual first exit and original matching data.
lemma matched_first_return_bulk_budget {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n))
    {ζ R : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, BulkInitialBudget ζ R (firstReturnPoint x p c q n) := by
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  obtain ⟨hXScale, hSScale, hXS⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  obtain ⟨hnorm, hsZero, hdomain⟩ := nearZeroInitial_of_scaled_limits windowScale
    (firstReturnPoint x p c q) (fun n => actualNativeEnergy .upper (firstReturnPoint x p c q n))
    secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
    (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
    windowScale_tendsto hXScale hSScale hXS bulk_constants_spec.1
  have hphase := reserved_phase_of_scaled_direction windowScale (firstReturnPoint x p c q)
    windowScale_tendsto hXScale
  have hImEnergy := scaled_norm_energy_im_limit windowScale (firstReturnPoint x p c q)
    (fun n => actualNativeEnergy .upper (firstReturnPoint x p c q n))
    windowScale_tendsto hXScale hSScale
  have hpositive := matched_first_return_positive_jet hm p c q hcy
  filter_upwards [hcy, hdomain, hphase, hnorm.eventually_ge_atTop R,
    hsZero.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ζ / 4 by norm_num; positivity),
    hImEnergy.eventually_const_lt (by norm_num : (3 : ℝ) < 72 / 5), hpositive]
    with n hn hd hp hR hSmall hLower hv
  have hactual := seven_cycle_ordinary hn 6 1 (by norm_num)
  have hbase : actualNativeSolution .upper (firstReturnPoint x p c q n) = -4 :=
    hactual.2.1.trans ((positivePieceCoordinate_join 6).trans positive_base_coordinate)
  have hjet := actual_positive_entrance_sheet hbase hd.parameter.1 hv
  change deriv (actualNativeSolution .upper) (firstReturnPoint x p c q n) =
    positivePieceRoot 0 (actualNativeEnergy .upper (firstReturnPoint x p c q n)) 0 at hjet
  exact ⟨hR, hd.2.2.2.2.1, hp, hd.2.2.1, by simpa only [norm_zero] using hSmall.le,
    hLower.le, hactual.1, hbase, hjet⟩


lemma ActualBulkStep.centered_error_bound {x y : ℂ} (h : ActualBulkStep x y) :
    ‖actualNativeEnergy .upper y - actualNativeEnergy .upper x +
      2 * positiveNote9Period (actualNativeEnergy .upper x) / x‖ ≤ nearZeroEnergyRadius ‖x‖ := by
  obtain ⟨hsR, q, hq, rfl⟩ := h.positive_lift
  have hm := hq.1.1 6 ⟨1, by norm_num⟩
  rw [hm.2.2.2]
  have hn := q.energy_83 6 ⟨1, by norm_num⟩
  rw [positivePartialJ_end] at hn
  convert hn using 1
  · congr 1
    ring
  · rfl

lemma bulk_error_radius_comparison {ρ r : ℝ} (hρ : 2 ≤ ρ)
    (hlo : ρ / 2 ≤ r) (hup : r ≤ 2 * ρ) :
    nearZeroEnergyRadius r ≤ 4 * nearZeroEnergyConstant * nearZeroLog (2 * ρ) / ρ ^ 2 := by
  have hρp : 0 < ρ := by linarith
  have hr : 0 < r := by linarith
  have hCE : 0 ≤ nearZeroEnergyConstant := by norm_num [nearZeroEnergyConstant]
  have hLog : nearZeroLog r ≤ nearZeroLog (2 * ρ) :=
    add_le_add (le_refl _) (Real.log_le_log hr hup)
  have hL : 0 ≤ nearZeroLog (2 * ρ) :=
    (nearZeroLog_ge_one (by linarith : 1 ≤ 2 * ρ)).trans' (by norm_num)
  have hsq : ρ ^ 2 / 4 ≤ r ^ 2 := by nlinarith [mul_le_mul hlo hlo (by positivity) hr.le]
  unfold nearZeroEnergyRadius
  calc
    _ ≤ nearZeroEnergyConstant * nearZeroLog (2 * ρ) / r ^ 2 := by gcongr
    _ ≤ nearZeroEnergyConstant * nearZeroLog (2 * ρ) / (ρ ^ 2 / 4) :=
      div_le_div_of_nonneg_left (mul_nonneg hCE hL) (by positivity) hsq
    _ = _ := by field_simp

def bulkCenteredEnergyDefect (ζ : ℝ) (x : ℂ) (τ : ℕ) : ℂ :=
  Finset.sum (Finset.range τ) (fun k =>
    bulkOrbitEnergy ζ x (k + 1) - bulkOrbitEnergy ζ x k +
      2 * positiveNote9Period (bulkOrbitEnergy ζ x k) / bulkOrbit ζ x k)

set_option maxHeartbeats 800000 in
-- This cumulative centered energy error is small; reciprocal-time errors are not called o(1).
lemma actual_finite_bulk_centered_error {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (hζ : 0 < ζ) (hρ : 2 ≤ ‖x‖) (hHorizon : 2 / ζ ≤ ‖x‖)
    (hIm : x.im < 0) (hphase : |x.re| ≤ (1 / 4000 : ℝ) * (-x.im))
    (hx : IsActualFiniteBulkExit ζ x τ) :
    ‖bulkCenteredEnergyDefect ζ x τ‖ ≤
      8 * ζ * nearZeroEnergyConstant * nearZeroLog (2 * ‖x‖) / ‖x‖ := by
  have hρp : 0 < ‖x‖ := by linarith
  let B := 4 * nearZeroEnergyConstant * nearZeroLog (2 * ‖x‖) / ‖x‖ ^ 2
  have hB : 0 ≤ B := by
    have hCE : 0 ≤ nearZeroEnergyConstant := by norm_num [nearZeroEnergyConstant]
    have hL : 0 ≤ nearZeroLog (2 * ‖x‖) :=
      (nearZeroLog_ge_one (by linarith : 1 ≤ 2 * ‖x‖)).trans' (by norm_num)
    dsimp only [B]
    positivity
  have hbound (k : ℕ) (hk : k < τ) :
      ‖bulkOrbitEnergy ζ x (k + 1) - bulkOrbitEnergy ζ x k +
        2 * positiveNote9Period (bulkOrbitEnergy ζ x k) / bulkOrbit ζ x k‖ ≤ B := by
    have hStep := (hx.2.2.1 k hk).2.2
    have hd := hx.2.2.2.1 k hk.le
    have hg := bulk_phase_stability hIm hphase hd
    exact hStep.centered_error_bound.trans (bulk_error_radius_comparison hρ hg.2.2.1 hg.2.2.2)
  have hτ : (τ : ℝ) ≤ 2 * ζ * ‖x‖ :=
    (Nat.cast_le.mpr hx.2.1).trans (bulkHorizon_bounds hζ hHorizon).2.2
  change ‖∑ k ∈ Finset.range τ, (bulkOrbitEnergy ζ x (k + 1) - bulkOrbitEnergy ζ x k +
    2 * positiveNote9Period (bulkOrbitEnergy ζ x k) / bulkOrbit ζ x k)‖ ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range τ, ‖bulkOrbitEnergy ζ x (k + 1) - bulkOrbitEnergy ζ x k +
        2 * positiveNote9Period (bulkOrbitEnergy ζ x k) / bulkOrbit ζ x k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range τ, B :=
      Finset.sum_le_sum (fun k hk => hbound k (Finset.mem_range.mp hk))
    _ = (τ : ℝ) * B := by simp
    _ ≤ (2 * ζ * ‖x‖) * B := mul_le_mul_of_nonneg_right hτ hB
    _ = _ := by dsimp only [B]; field_simp; ring

lemma bulk_centered_error_budget_tendsto (ζ : ℝ) :
    Tendsto (fun ρ : ℝ => 8 * ζ * nearZeroEnergyConstant * nearZeroLog (2 * ρ) / ρ)
      atTop (𝓝 0) := by
  have hh := (nearZeroLog_div_tendsto.comp
    (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2))).const_mul
      (16 * ζ * nearZeroEnergyConstant)
  have he : ∀ᶠ ρ : ℝ in atTop,
      (16 * ζ * nearZeroEnergyConstant) * (nearZeroLog (ρ * 2) / (ρ * 2)) =
        8 * ζ * nearZeroEnergyConstant * nearZeroLog (2 * ρ) / ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [mul_comm ρ 2]
    field_simp
    ring
  simpa only [mul_zero] using hh.congr' he

/-- The bulk-return counter is 1+tau after the sealed first return; entrance n is unchanged. -/
theorem exists_actual_entrance_to_fixed_bulk :
    ∃ (ζ R : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ) (p : ℕ → Fin 3 → PrefixSpace)
      (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ),
      0 < ζ ∧ 0 < R ∧ IsCompact (fixedBulkCompact ζ) ∧
      fixedBulkCompact ζ ⊆ compactReturnDomain ∧ HasOriginalMatchingData w x N₀ ∧
      (∀ n : ℕ, ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n) → τ n = 0) ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) ∧
        BulkInitialBudget ζ R (firstReturnPoint x p c q n) ∧
        IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) ∧ 2 ≤ 1 + τ n) ∧
      Tendsto (fun n => ‖bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)‖) atTop atTop ∧
      Tendsto (fun n => (bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)).im) atTop atBot ∧
      Tendsto (fun n => bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n))
        atTop (𝓝 0) := by
  classical
  obtain ⟨ζ, R, hζ, _, _, hR, hK, hKsub, hstop⟩ := exists_actual_bulk_stopping_parameters
  obtain ⟨_, _, w, x, N₀, p, c, q, _, _, _, hm, _, hXS, hfirst⟩ :=
    exists_actual_second_nearZero_return
  have hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) :=
    hfirst.mono (fun _ hn => hn.1)
  have hBudget := matched_first_return_bulk_budget (R := R) hm p c q hcy hζ
  let τ := fun n : ℕ => if h : BulkInitialBudget ζ R (firstReturnPoint x p c q n)
    then Classical.choose (hstop (firstReturnPoint x p c q n) h) else 0
  have hFallback (n : ℕ) (hn : ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n)) : τ n = 0 := by
    simp only [τ, dite_eq_right hn]
  have hExit : ∀ᶠ n : ℕ in atTop, IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) := by
    filter_upwards [hBudget] with n hn
    simp only [τ, dite_eq_left hn]
    exact Classical.choose_spec (hstop (firstReturnPoint x p c q n) hn)
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  obtain ⟨hXScale, hSScale, _⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  have hNorm : Tendsto (fun n => ‖firstReturnPoint x p c q n‖) atTop atTop := by
    exact (nearZeroInitial_of_scaled_limits windowScale (firstReturnPoint x p c q)
      (fun n => actualNativeEnergy .upper (firstReturnPoint x p c q n))
      secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
      (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
      windowScale_tendsto hXScale hSScale hXS bulk_constants_spec.1).1
  have hBulkNorm : Tendsto (fun n => ‖bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)‖)
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hNorm.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hExit] with n hn
    simpa only [div_eq_mul_inv, one_mul] using hn.2.2.2.2.2.2.1
  have hNegIm : Tendsto (fun n => -(bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)).im)
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hNorm.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hExit] with n hn
    have hi := hn.2.2.2.2.2.2.2.2
    linarith
  have hBulkIm : Tendsto (fun n => (bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)).im)
      atTop atBot := by
    simpa only [Function.comp_def, neg_neg] using tendsto_neg_atTop_atBot.comp hNegIm
  have hDefect : Tendsto (fun n =>
      bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      ((bulk_centered_error_budget_tendsto ζ).comp hNorm)
    filter_upwards [hExit, hBudget, hNorm.eventually_ge_atTop 2,
      hNorm.eventually_ge_atTop (2 / ζ)] with n hn hb hρ hHorizon
    exact actual_finite_bulk_centered_error hζ hρ hHorizon hb.2.1 hb.2.2.1 hn
  refine ⟨ζ, R, w, x, N₀, p, c, q, τ, hζ, hR, hK, hKsub, hm, hFallback, ?_,
    hBulkNorm, hBulkIm, hDefect⟩
  filter_upwards [hcy, hBudget, hExit] with n hn hb he
  exact ⟨hn, hb, he, by have hpos := he.1; omega⟩

end WP.Analysis.PainleveFiniteBulk
