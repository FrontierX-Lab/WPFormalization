import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNearZeroPositiveReturn

/-! The original matching entrance and its genuine first exit supply a second near-zero return. -/
noncomputable section
namespace WP.Analysis.PainleveNearZeroReturn
open Complex Set Filter Metric MeasureTheory
open PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalContour
open PainleveBorel PainleveNativeEnergy PainleveNativeActual PainleveNativeLowerContour
open PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance PainleveInitialMatching
open scoped Topology

def secondEntranceEnergyCoefficient : ℂ := entranceEnergyCoefficient + 48 / 5

lemma secondEntranceEnergyCoefficient_coordinates :
    secondEntranceEnergyCoefficient.re = 72 / 5 ∧
    secondEntranceEnergyCoefficient.im = 8 * Real.sqrt 3 / 5 ∧
    |(I * secondEntranceEnergyCoefficient).re| < (I * secondEntranceEnergyCoefficient).im ∧
    10 < ‖secondEntranceEnergyCoefficient‖ := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  have hbound : Real.sqrt 3 < 2 := by nlinarith
  have hre : secondEntranceEnergyCoefficient.re = 72 / 5 := by
    norm_num [secondEntranceEnergyCoefficient, entranceEnergyCoefficient]
  have him : secondEntranceEnergyCoefficient.im = 8 * Real.sqrt 3 / 5 := by
    norm_num [secondEntranceEnergyCoefficient, entranceEnergyCoefficient]
  refine ⟨hre, him, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, hre, him, abs_neg,
      abs_of_nonneg (show 0 ≤ 8 * Real.sqrt 3 / 5 by positivity)]
    linarith
  · have hh := Complex.re_le_norm secondEntranceEnergyCoefficient
    linarith

set_option maxHeartbeats 1000000 in
-- All normal cone conditions follow from scaled limits; no return-domain invariant is an input.
lemma nearZeroInitial_of_scaled_limits (r : ℕ → ℝ) (X S : ℕ → ℂ) (C : ℂ)
    (hCcone : |(I * C).re| < (I * C).im) (hCnorm : 1 < ‖C‖)
    (hr : Tendsto r atTop atTop)
    (hX : Tendsto (fun n => X n / (r n : ℂ)) atTop (𝓝 (-I)))
    (hS : Tendsto (fun n => (r n : ℂ) * S n) atTop
      (𝓝 (I * C)))
    (hXS : Tendsto (fun n => X n * S n) atTop (𝓝 C))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ‖X n‖) atTop atTop ∧
    Tendsto S atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, NearZeroInitial η (S n) (X n) := by
  have hrp : ∀ᶠ n : ℕ in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hXnorm : Tendsto (fun n => ‖X n / (r n : ℂ)‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [norm_neg, Complex.norm_I] using hX.norm
  have hXhalf := hXnorm.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hXgrow : Tendsto (fun n => ‖X n‖) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hr.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hrp, hXhalf] with n hn hhalf
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn] at hhalf
    have hh := (lt_div_iff₀ hn).mp hhalf
    linarith
  have hi := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hr).ofReal
  have hSzero : Tendsto S atTop (𝓝 0) := by
    have hh := hS.mul hi
    have he : ∀ᶠ n : ℕ in atTop, (r n : ℂ) * S n * ((r n)⁻¹ : ℝ) = S n := by
      filter_upwards [hrp] with n hn
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    simpa only [Complex.ofReal_zero, mul_zero] using hh.congr' he
  have hSr := Complex.continuous_re.continuousAt.tendsto.comp hS
  have hSi := Complex.continuous_im.continuousAt.tendsto.comp hS
  have hcone := (hSi.sub hSr.abs).eventually_const_lt
    (sub_pos.mpr hCcone)
  have hXr := Complex.continuous_re.continuousAt.tendsto.comp hX
  have hXi := Complex.continuous_im.continuousAt.tendsto.comp hX
  have hphase := ((hXi.neg.const_mul (1 / 1000 : ℝ)).sub hXr.abs).eventually_const_lt
    (by norm_num : (0 : ℝ) < (1 / 1000) * (-(-I : ℂ).im) - |(-I : ℂ).re|)
  have hnegative := hXi.eventually_lt_const (by norm_num : (-I : ℂ).im < 0)
  have hproduct := hXS.norm.eventually_const_lt
    hCnorm
  have hsmall := hSzero.norm.eventually_lt_const (by simpa only [norm_zero] using hη)
  refine ⟨hXgrow, hSzero, ?_⟩
  filter_upwards [hrp, hcone, hphase, hnegative, hproduct, hsmall,
    hXgrow.eventually_ge_atTop 1] with n hn hcn hpn hneg hprod hsn hnorm
  have hSim : 0 < (S n).im := by
    simp only [Function.comp_def, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero] at hcn
    have hpos : 0 < r n * (S n).im := by linarith [abs_nonneg (r n * (S n).re)]
    exact (mul_pos_iff.mp hpos).resolve_right (by intro h; linarith [h.1]) |>.2
  have hSnorm : 0 < ‖S n‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, Complex.zero_im] at hSim
    exact (lt_irrefl 0) hSim
  have hScone : |(S n).re| ≤ (S n).im := by
    simp only [Function.comp_def, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, abs_mul, abs_of_pos hn] at hcn
    exact (mul_le_mul_iff_right₀ hn).mp (by linarith : r n * |(S n).re| ≤ r n * (S n).im)
  have hXneg : (X n).im < 0 := by
    have hh : (X n).im / r n < 0 / r n := by
      simpa only [Function.comp_def, Complex.div_ofReal_im, zero_div] using hneg
    exact (div_lt_div_iff_of_pos_right hn).mp hh
  have hXphase : |(X n).re| ≤ (1 / 1000 : ℝ) * (-(X n).im) := by
    simp only [Function.comp_def, Complex.div_ofReal_re, Complex.div_ofReal_im,
      abs_div, abs_of_pos hn] at hpn
    have heq : (1 / 1000 : ℝ) * (-((X n).im / r n)) =
        ((1 / 1000 : ℝ) * (-(X n).im)) / r n := by ring
    rw [heq] at hpn
    have hh : |(X n).re| / r n < ((1 / 1000 : ℝ) * (-(X n).im)) / r n := by linarith
    exact ((div_lt_div_iff_of_pos_right hn).mp hh).le
  refine ⟨hSnorm, by simpa only [norm_zero] using hsn.le, hScone, hnorm, hXneg, hXphase, ?_⟩
  simpa only [norm_mul] using hprod


def firstReturnPoint (x : ℕ → ℂ) (p : ℕ → Fin 3 → PrefixSpace)
    (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace) (n : ℕ) : ℂ :=
  sevenCurveX (x n) (p n) (c n) (q n) 6 1

lemma matched_sigma_controls {w x : ℕ → ℂ} {N₀ : ℕ} (hm : HasOriginalMatchingData w x N₀) :
    Tendsto (fun n => criticalSigma (x n) (actualNativeEnergy .upper (x n))) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      4 / ‖x n‖ ≤ ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 32 / ‖x n‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤
        2 * (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im ∧
      criticalSigma (x n) (actualNativeEnergy .upper (x n)) ∈ note9FullDomain) := by
  obtain ⟨hx, _, _, hw, _, hnorm, _⟩ := hm
  have hb : ∀ᶠ n : ℕ in atTop,
      4 / ‖x n‖ ≤ ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 32 / ‖x n‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤
        2 * (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im := by
    simpa only [hx] using critical_actual_sigma_sector w hw
  have hzero : Tendsto (fun n => criticalSigma (x n) (actualNativeEnergy .upper (x n)))
      atTop (𝓝 0) := by
    have hi := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnorm).const_mul 32
    have hb0 : Tendsto (fun n => 32 / ‖x n‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hi.congr (fun n => by
        simp only [Function.comp_apply, div_eq_mul_inv])
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hb.mono (fun _ h => h.2.1)) hb0
  refine ⟨hzero, ?_⟩
  filter_upwards [hb, hzero.norm.eventually_lt_const
    (by norm_num : ‖(0 : ℂ)‖ < 1 / 200), hnorm.eventually_gt_atTop 0] with n hn hs hxp
  have hIm : 0 < (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im := by
    have hp : 0 < 4 / ‖x n‖ := by positivity
    linarith [hn.1, hn.2.2]
  exact ⟨hn.1, hn.2.1, hn.2.2, hIm, by linarith⟩

set_option maxHeartbeats 800000 in
-- The first cycle is the sealed old actual one; its logarithmic time displacement is not reset.
lemma matched_first_return_relative {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => firstReturnPoint x p c q n / x n) atTop (𝓝 1) := by
  obtain ⟨T, _, hseed⟩ := exists_critical_suffix_seed_threshold
  have hnorm := hm.2.2.2.2.2.1
  have hb : ∀ᶠ n : ℕ in atTop,
      ‖firstReturnPoint x p c q n - x n‖ ≤ suffixRadius ‖x n‖ := by
    filter_upwards [hcy, hnorm.eventually_ge_atTop T] with n hn hx
    obtain ⟨hbig, hL, hE⟩ := hseed ‖x n‖ hx
    exact seven_cycle_displacement hn (by linarith) hL hE 6 1 (by norm_num)
  have herror : Tendsto (fun n => (firstReturnPoint x p c q n - x n) / x n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hb.mono fun n hn => by
        rw [norm_div]
        exact div_le_div_of_nonneg_right hn (norm_nonneg _))
      (suffixRadius_div_tendsto.comp hnorm)
  have hh := herror.add_const (1 : ℂ)
  have he : ∀ᶠ n : ℕ in atTop,
      (firstReturnPoint x p c q n - x n) / x n + 1 = firstReturnPoint x p c q n / x n := by
    filter_upwards [hnorm.eventually_gt_atTop 0] with n hn
    have hx : x n ≠ 0 := norm_pos_iff.mp hn
    field_simp
    ring
  simpa only [zero_add] using hh.congr' he


set_option maxHeartbeats 1000000 in
-- The first exit sheet is inherited from the sealed actual lift, not guessed from a square.
lemma matched_first_return_positive_jet {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n)) :
    ∀ᶠ n : ℕ in atTop,
      0 < (deriv (actualNativeSolution .upper) (firstReturnPoint x p c q n)).im := by
  obtain ⟨δ, T, hδ, _, hcompare⟩ := exists_seven_root_comparison
  have hdata := hm
  obtain ⟨hx, _, _, hw, _, hnorm, _, _, h24, _⟩ := hdata
  have hs0 : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    simpa only [hx] using actual_energy_zero w hw
  obtain ⟨N, _, hN⟩ := h24 1 (by norm_num)
  obtain ⟨hσzero, hσcontrol⟩ := matched_sigma_controls hm
  have herror := (sevenRootError_tendsto.comp hnorm).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hcy, hσcontrol, hs0.norm.eventually_lt_const (by simpa only [norm_zero] using hδ),
    hnorm.eventually_ge_atTop T, eventually_ge_atTop N, herror,
    hσzero.norm.eventually_lt_const (by norm_num : ‖(0 : ℂ)‖ < 1)]
    with n hn hσ hs hxT hnN herr hσsmall
  have h24n := hN n hnN
  have hcmp := hcompare (actualNativeEnergy .upper (x n)) (x n)
    h24n.2.2.2.1.le hs.le h24n.2.2.2.2.2.1.le hxT hσ.1 hσ.2.1 hσ.2.2.1
    (p n) (c n) (q n) hn 6 1 (by norm_num)
  have hbase := compact_base_root_im_lower
    (show criticalSigma (x n) (actualNativeEnergy .upper (x n)) ∈ compactReturnDomain
      from ⟨hσ.2.2.2.1, by linarith [hσsmall]⟩)
  have hjoin := positivePieceRoot_join 6 hσ.2.2.2
  rw [hjoin] at hcmp
  have hmend := seven_cycle_ordinary hn 6 1 (by norm_num)
  have hi := Complex.abs_im_le_norm
    (sevenCurveV (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) 6 1 -
      positivePieceRoot 0 (criticalSigma (x n) (actualNativeEnergy .upper (x n))) 0)
  have him := (abs_le.mp (hi.trans (hcmp.trans herr.le))).1
  simp only [Complex.sub_im] at him
  change 0 < (deriv (actualNativeSolution .upper)
    (sevenCurveX (x n) (p n) (c n) (q n) 6 1)).im
  rw [hmend.2.2.1]
  linarith


set_option maxHeartbeats 1000000 in
-- The dynamic +48/5 first-cycle flux is combined with its true logarithmic displacement.
lemma matched_first_return_scaled_limits {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n))
    (hflux : Tendsto (fun n => x n *
      (actualNativeEnergy .upper (firstReturnPoint x p c q n) - actualNativeEnergy .upper (x n)))
      atTop (𝓝 (48 / 5))) :
    Tendsto (fun n => firstReturnPoint x p c q n / (windowScale n : ℂ)) atTop (𝓝 (-I)) ∧
    Tendsto (fun n => (windowScale n : ℂ) *
      actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
      (𝓝 (I * secondEntranceEnergyCoefficient)) ∧
    Tendsto (fun n => firstReturnPoint x p c q n *
      actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
      (𝓝 secondEntranceEnergyCoefficient) := by
  have hdata := hm
  obtain ⟨hx, _, _, hw, _, hnorm, he, _⟩ := hdata
  have hrelative := matched_first_return_relative hm p c q hcy
  have hbaseScale : Tendsto (fun n => x n / (windowScale n : ℂ)) atTop (𝓝 (-I)) := by
    simpa only [hx] using moving_window_coordinate_scale w hw
  have hxne : ∀ᶠ n : ℕ in atTop, x n ≠ 0 :=
    (hnorm.eventually_gt_atTop 0).mono (fun _ hn => norm_pos_iff.mp hn)
  have hrne : ∀ᶠ n : ℕ in atTop, (windowScale n : ℂ) ≠ 0 :=
    (windowScale_tendsto.eventually_gt_atTop 0).mono (fun _ hn =>
      Complex.ofReal_ne_zero.mpr hn.ne')
  have hOldXS : Tendsto (fun n => x n *
      actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
      (𝓝 secondEntranceEnergyCoefficient) := by
    have hh := he.add hflux
    convert hh using 1
    · funext n
      ring
    · rfl
  have hXScale : Tendsto (fun n => firstReturnPoint x p c q n / (windowScale n : ℂ))
      atTop (𝓝 (-I)) := by
    have hh := hrelative.mul hbaseScale
    have heq : ∀ᶠ n : ℕ in atTop,
        (firstReturnPoint x p c q n / x n) * (x n / (windowScale n : ℂ)) =
          firstReturnPoint x p c q n / (windowScale n : ℂ) := by
      filter_upwards [hxne, hrne] with n hn hr
      field_simp
    simpa only [one_mul] using hh.congr' heq
  have hSScale : Tendsto (fun n => (windowScale n : ℂ) *
      actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
      (𝓝 (I * secondEntranceEnergyCoefficient)) := by
    have hh := hOldXS.div hbaseScale (by simp : (-I : ℂ) ≠ 0)
    have heq : ∀ᶠ n : ℕ in atTop,
        (x n * actualNativeEnergy .upper (firstReturnPoint x p c q n)) /
          (x n / (windowScale n : ℂ)) = (windowScale n : ℂ) *
            actualNativeEnergy .upper (firstReturnPoint x p c q n) := by
      filter_upwards [hxne, hrne] with n hn hr
      field_simp
    have hC : secondEntranceEnergyCoefficient / (-I) = I * secondEntranceEnergyCoefficient := by
      simp [div_eq_mul_inv, mul_comm]
    simpa only [hC] using hh.congr' heq
  have hXS : Tendsto (fun n => firstReturnPoint x p c q n *
      actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
      (𝓝 secondEntranceEnergyCoefficient) := by
    have hh := hrelative.mul hOldXS
    have heq : ∀ᶠ n : ℕ in atTop,
        (firstReturnPoint x p c q n / x n) * (x n *
          actualNativeEnergy .upper (firstReturnPoint x p c q n)) =
        firstReturnPoint x p c q n * actualNativeEnergy .upper (firstReturnPoint x p c q n) := by
      filter_upwards [hxne] with n hn
      field_simp
    simpa only [one_mul] using hh.congr' heq
  exact ⟨hXScale, hSScale, hXS⟩

lemma originalEntrance_coefficient_cone :
    |(I * entranceEnergyCoefficient).re| < (I * entranceEnergyCoefficient).im := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  have hbound : Real.sqrt 3 < 2 := by nlinarith
  norm_num [entranceEnergyCoefficient, Complex.mul_re, Complex.mul_im,
    abs_of_nonneg (show 0 ≤ 8 * Real.sqrt 3 / 5 by positivity)]
  linarith

lemma matched_original_enters_nearZero {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, NearZeroInitial η (actualNativeEnergy .upper (x n)) (x n) := by
  have hdata := hm
  obtain ⟨hx, _, _, hw, _, _, he, _⟩ := hdata
  have hX : Tendsto (fun n => x n / (windowScale n : ℂ)) atTop (𝓝 (-I)) := by
    simpa only [hx] using moving_window_coordinate_scale w hw
  have hS : Tendsto (fun n => (windowScale n : ℂ) * actualNativeEnergy .upper (x n)) atTop
      (𝓝 (I * entranceEnergyCoefficient)) := by
    simpa only [hx] using actual_window_rho_energy w hw
  exact (nearZeroInitial_of_scaled_limits windowScale x (fun n => actualNativeEnergy .upper (x n))
    entranceEnergyCoefficient originalEntrance_coefficient_cone
    entranceEnergyCoefficient_norm_bounds.1
    windowScale_tendsto hX hS he hη).2.2


/-- One original matching tuple, its sealed first cycle, and a genuine second positive return.
The entrance integer n remains the original phase index throughout. -/
theorem exists_actual_second_nearZero_return :
    ∃ (η T : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ) (p : ℕ → Fin 3 → PrefixSpace)
      (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace),
      0 < η ∧ η ≤ nearZeroRadius ∧ 0 < T ∧ HasOriginalMatchingData w x N₀ ∧
      (∀ᶠ n : ℕ in atTop, NearZeroInitial η (actualNativeEnergy .upper (x n)) (x n)) ∧
      Tendsto (fun n => firstReturnPoint x p c q n *
        actualNativeEnergy .upper (firstReturnPoint x p c q n)) atTop
        (𝓝 secondEntranceEnergyCoefficient) ∧
      ∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) ∧
        AnalyticAt ℂ (actualNativeSolution .upper) (firstReturnPoint x p c q n) ∧
        actualNativeSolution .upper (firstReturnPoint x p c q n) = -4 ∧
        firstReturnPoint x p c q n ≠ x n ∧
        10 < ‖firstReturnPoint x p c q n *
          actualNativeEnergy .upper (firstReturnPoint x p c q n)‖ ∧
        NearZeroInitial η (actualNativeEnergy .upper (firstReturnPoint x p c q n))
          (firstReturnPoint x p c q n) ∧
        ∃ (hsR : NearZeroInitial nearZeroRadius
          (actualNativeEnergy .upper (firstReturnPoint x p c q n)) (firstReturnPoint x p c q n))
          (r₂ : NearZeroVolterraData (actualNativeEnergy .upper (firstReturnPoint x p c q n))
            (firstReturnPoint x p c q n) hsR), IsActualNearZeroReturn r₂ := by
  obtain ⟨η, T, hη, hηR, hT, hreturn⟩ := exists_actual_nearZero_return
  obtain ⟨w, x, N₀, p, c, q, hm, hfirst, hflux⟩ := exists_actual_positive_first_return
  have hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) :=
    hfirst.mono (fun _ hn => hn.1)
  obtain ⟨hXScale, hSScale, hXS⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  obtain ⟨hXgrow, _, hdomain⟩ := nearZeroInitial_of_scaled_limits windowScale
    (firstReturnPoint x p c q)
    (fun n => actualNativeEnergy .upper (firstReturnPoint x p c q n))
    secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
    (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
    windowScale_tendsto hXScale hSScale hXS hη
  have hpositive := matched_first_return_positive_jet hm p c q hcy
  have hlargeProduct := hXS.norm.eventually_const_lt
    secondEntranceEnergyCoefficient_coordinates.2.2.2
  refine ⟨η, T, w, x, N₀, p, c, q, hη, hηR, hT, hm,
    matched_original_enters_nearZero hm hη, hXS, ?_⟩
  filter_upwards [hfirst, hdomain, hXgrow.eventually_ge_atTop T, hpositive, hlargeProduct]
    with n hn hd hx hv hprod
  have hsheet := actual_positive_entrance_sheet hn.2.2.1 hd.parameter.1 hv
  change deriv (actualNativeSolution .upper) (firstReturnPoint x p c q n) =
    positivePieceRoot 0 (actualNativeEnergy .upper (firstReturnPoint x p c q n)) 0 at hsheet
  obtain ⟨hsR, r₂, hr₂⟩ := hreturn (actualNativeEnergy .upper (firstReturnPoint x p c q n))
    (firstReturnPoint x p c q n) hd hx hn.2.1 hn.2.2.1 hsheet
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hprod, hd, hsR, r₂, hr₂⟩

end WP.Analysis.PainleveNearZeroReturn
