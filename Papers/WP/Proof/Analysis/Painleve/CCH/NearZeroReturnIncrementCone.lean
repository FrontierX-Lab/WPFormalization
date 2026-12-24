import Papers.WP.Proof.Analysis.Painleve.CCH.FiniteLogReturnBudget

/-! Quantitative energy growth is supplied by the actual uniform return, with its true drift. -/
noncomputable section
namespace WP.Analysis.PainleveFiniteBulk
open Complex Set Filter Metric MeasureTheory
open PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open PainleveBorel PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveNativeLowerContour PainleveNativeNote9Graph
open scoped Topology

set_option maxHeartbeats 800000 in
-- Both real and imaginary increments use the original complex inverse time, not a static replacement.
lemma return_increment_cone_algebra {J e d : ℂ} (he : 0 < e.im)
    (hphase : |e.re| ≤ (1 / 1000 : ℝ) * e.im)
    (hJ : ‖J - (-24 / 5 : ℂ)‖ ≤ 1 / 100) (hd : ‖d‖ ≤ ‖e‖ / 100) :
    2 * ‖e‖ ≤ (-2 * J * e + d).im ∧ (-2 * J * e + d).im ≤ 20 * ‖e‖ ∧
      |(-2 * J * e + d).re| ≤ (-2 * J * e + d).im / 4 := by
  have hcone : |e.re| ≤ e.im := hphase.trans (by linarith)
  have hen := complex_cone_norm hcone
  have hr := abs_le.mp ((Complex.abs_re_le_norm (J - (-24 / 5 : ℂ))).trans hJ)
  have hi := (Complex.abs_im_le_norm (J - (-24 / 5 : ℂ))).trans hJ
  norm_num [Complex.sub_re, Complex.sub_im] at hr hi
  have hr' : -(1 / 100 : ℝ) ≤ J.re + 24 / 5 ∧ J.re + 24 / 5 ≤ 1 / 100 := by
    exact hr
  have hi' : |J.im| ≤ 1 / 100 := by simpa using hi
  have hJre : |J.re| ≤ 5 := abs_le.mpr ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have hprod : |J.im * e.re| ≤ (1 / 100000 : ℝ) * e.im := by
    rw [abs_mul]
    exact (mul_le_mul hi' hphase (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hp := abs_le.mp hprod
  have hdi := abs_le.mp ((Complex.abs_im_le_norm d).trans hd)
  have hdim : 4 * e.im ≤ (-2 * J * e + d).im := by
    norm_num [Complex.mul_im, Complex.mul_re, Complex.add_im]
    nlinarith [mul_le_mul_of_nonneg_right hr'.2 he.le]
  have hreal : |(-2 * J * e).re| ≤ (3 / 100 : ℝ) * e.im := by
    have hid : (-2 * J * e).re = -2 * (J.re * e.re - J.im * e.im) := by
      norm_num [Complex.mul_re, Complex.mul_im]
      ring
    rw [hid, abs_mul]
    norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (show (0 : ℝ) ≤ 2 by norm_num)).trans
    rw [abs_mul, abs_mul, abs_of_pos he]
    calc
      _ ≤ 2 * (5 * ((1 / 1000 : ℝ) * e.im) + (1 / 100) * e.im) := by gcongr
      _ = _ := by ring
  have hre : |(-2 * J * e + d).re| ≤ (1 / 20 : ℝ) * e.im := by
    rw [Complex.add_re]
    have hh := (abs_add_le (-2 * J * e).re d.re).trans
      (add_le_add hreal ((Complex.abs_re_le_norm d).trans hd))
    linarith
  have hJn : ‖J‖ ≤ 5 := by
    have hh := norm_sub_norm_le J (-24 / 5 : ℂ)
    norm_num only [norm_neg, norm_div, norm_ofNat] at hh
    linarith
  have hn : ‖-2 * J * e + d‖ ≤ 20 * ‖e‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    norm_num only [norm_neg, norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hJn (norm_nonneg e)]
  exact ⟨by linarith, (Complex.im_le_norm _).trans hn, by linarith⟩

lemma exists_bulk_period_accuracy (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ s : ℂ, 0 < s.im → ‖s‖ ≤ η → ‖positiveNote9Period s - (-24 / 5 : ℂ)‖ ≤ ε := by
  have hlim : Tendsto positiveNote9Period (𝓝[lowerContourDomain] (0 : ℂ))
      (𝓝 (-24 / 5 : ℂ)) :=
    nativeNote9CWPeriod_zero_limit.congr (fun s => (positiveNote9Period_eq s).symm)
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨min (1 / 12) (δ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hIm hs
  have hsD : s ∈ lowerContourDomain := ⟨hIm, by linarith [hs.trans (min_le_left _ _)]⟩
  have hdist : dist s 0 < δ := by
    simpa only [dist_zero_right] using (hs.trans (min_le_right _ _)).trans_lt (by linarith)
  have hh : ‖positiveNote9Period s - (-24 / 5 : ℂ)‖ < ε := by
    simpa only [dist_eq_norm] using hclose hsD hdist
  exact hh.le

lemma exists_bulk_error_threshold : ∃ T : ℝ, 0 < T ∧ ∀ ρ : ℝ, T ≤ ρ →
    1 ≤ ρ ∧ nearZeroEnergyRadius ρ ≤ 1 / ρ / 100 := by
  have hh := nearZeroLog_div_tendsto.const_mul nearZeroEnergyConstant
  have he : Tendsto (fun ρ : ℝ => nearZeroEnergyConstant * nearZeroLog ρ / ρ)
      atTop (𝓝 0) := by
    convert hh using 1
    · funext ρ
      ring
    · simp
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100))
  refine ⟨max T 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro ρ hρ
  have hr : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hrp : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  refine ⟨hr, ?_⟩
  calc
    _ = (nearZeroEnergyConstant * nearZeroLog ρ / ρ) / ρ := by
      unfold nearZeroEnergyRadius
      ring
    _ ≤ (1 / 100 : ℝ) / ρ := div_le_div_of_nonneg_right
      (hT ρ ((le_max_left _ _).trans hρ)) hrp.le
    _ = _ := by ring


/-- A proved actual return with increment bounds and an ordinary seven-piece witness. -/
structure ActualBulkStep (x y : ℂ) : Prop where
  regular : AnalyticAt ℂ (actualNativeSolution .upper) y
  base_value : actualNativeSolution .upper y = -4
  base_jet : deriv (actualNativeSolution .upper) y =
    positivePieceRoot 0 (actualNativeEnergy .upper y) 0
  nontrivial : y ≠ x
  energy_lower : 2 / ‖x‖ ≤ (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im
  energy_upper : (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im ≤ 20 / ‖x‖
  energy_cone : |(actualNativeEnergy .upper y - actualNativeEnergy .upper x).re| ≤
    (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im / 4
  time_bound : ‖y - x‖ ≤ 51200 * (1 + Real.log (1 / ‖actualNativeEnergy .upper x‖))
  positive_lift : ∃ (hsR : NearZeroInitial nearZeroRadius (actualNativeEnergy .upper x) x)
    (q : NearZeroVolterraData (actualNativeEnergy .upper x) x hsR),
      IsActualNearZeroReturn q ∧ y = q.position 6 ⟨1, by norm_num⟩

set_option maxHeartbeats 1000000 in
-- Actual normal return and the zero-period limit supply every one-step quantitative premise.
theorem exists_actual_bulk_step : ∃ η T : ℝ, 0 < η ∧ η ≤ nearZeroRadius ∧ 0 < T ∧
    ∀ x : ℂ, NearZeroInitial η (actualNativeEnergy .upper x) x → T ≤ ‖x‖ →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 (actualNativeEnergy .upper x) 0 →
      ∃ y : ℂ, ActualBulkStep x y := by
  obtain ⟨η₀, T₀, hη₀, hηR, hT₀, hreturn⟩ := exists_actual_nearZero_return
  obtain ⟨η₁, hη₁, hperiod⟩ := exists_bulk_period_accuracy (1 / 100) (by norm_num)
  obtain ⟨T₁, hT₁, herror⟩ := exists_bulk_error_threshold
  refine ⟨min η₀ η₁, max T₀ T₁, lt_min hη₀ hη₁, (min_le_left _ _).trans hηR,
    lt_of_lt_of_le hT₀ (le_max_left _ _), ?_⟩
  intro x hs hx ha hh hv
  let s := actualNativeEnergy .upper x
  obtain ⟨hsR, q, hq⟩ := hreturn s x (hs.mono (min_le_left _ _))
    ((le_max_left _ _).trans hx) ha hh hv
  let t₁ : PrefixTime := ⟨1, by norm_num⟩
  let y := q.position 6 t₁
  have hm := hq.1.1 6 t₁
  have hEn : actualNativeEnergy .upper y = q.energy 6 t₁ := hm.2.2.2
  have hδ : ‖q.correction 6 t₁‖ ≤ ‖x⁻¹‖ / 100 := by
    have hn := (nearZero_family_eval_norm q.correction 6 t₁).trans q.correction_bound
    have hh' := (herror ‖x‖ ((le_max_right _ _).trans hx)).2
    simpa only [norm_inv, one_div] using hn.trans hh'
  have hJ := hperiod s hs.parameter.1 (hs.2.1.trans (min_le_right _ _))
  have hc := return_increment_cone_algebra hs.inverse_phase.1 hs.inverse_phase.2 hJ hδ
  have hDelta : actualNativeEnergy .upper y - s =
      -2 * positiveNote9Period s * x⁻¹ + q.correction 6 t₁ := by
    rw [hEn, q.energy_apply, nearZeroPredictor, positivePartialJ_end]
    ring
  rw [← hDelta] at hc
  have hlow : 2 / ‖x‖ ≤ (actualNativeEnergy .upper y - s).im := by
    simpa only [norm_inv, div_eq_mul_inv] using hc.1
  have hup : (actualNativeEnergy .upper y - s).im ≤ 20 / ‖x‖ := by
    simpa only [norm_inv, div_eq_mul_inv] using hc.2.1
  have hbase : actualNativeSolution .upper y = -4 :=
    hm.2.1.trans ((positivePieceCoordinate_join 6).trans positive_base_coordinate)
  have hjet : deriv (actualNativeSolution .upper) y =
      positivePieceRoot 0 (actualNativeEnergy .upper y) 0 := by
    rw [hEn]
    exact hq.2.2.2
  exact ⟨y, hm.1, hbase, hjet, hq.2.1, hlow, hup, hc.2.2,
    q.logarithmic_time_bound 6 t₁, hsR, q, hq, rfl⟩

def bulkRadius : ℝ := Classical.choose exists_actual_bulk_step

def bulkThreshold : ℝ := Classical.choose (Classical.choose_spec exists_actual_bulk_step)

lemma bulk_constants_spec : 0 < bulkRadius ∧ bulkRadius ≤ nearZeroRadius ∧ 0 < bulkThreshold ∧
    ∀ x : ℂ, NearZeroInitial bulkRadius (actualNativeEnergy .upper x) x → bulkThreshold ≤ ‖x‖ →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 (actualNativeEnergy .upper x) 0 →
      ∃ y : ℂ, ActualBulkStep x y := Classical.choose_spec
  (Classical.choose_spec exists_actual_bulk_step)

def BulkAdmissible (x : ℂ) : Prop :=
  NearZeroInitial bulkRadius (actualNativeEnergy .upper x) x ∧ bulkThreshold ≤ ‖x‖ ∧
    AnalyticAt ℂ (actualNativeSolution .upper) x ∧ actualNativeSolution .upper x = -4 ∧
    deriv (actualNativeSolution .upper) x = positivePieceRoot 0 (actualNativeEnergy .upper x) 0

lemma exists_bulk_step_of_admissible {x : ℂ} (hx : BulkAdmissible x) :
    ∃ y : ℂ, ActualBulkStep x y :=
  bulk_constants_spec.2.2.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2

/-- The failed guard only totalizes this function and is excluded before the proved height stop. -/
def bulkStep (x : ℂ) : ℂ := by
  classical
  exact if h : BulkAdmissible x then Classical.choose (exists_bulk_step_of_admissible h) else x

lemma bulkStep_spec {x : ℂ} (hx : BulkAdmissible x) : ActualBulkStep x (bulkStep x) := by
  rw [bulkStep, dite_eq_left hx]
  exact Classical.choose_spec (exists_bulk_step_of_admissible hx)

end WP.Analysis.PainleveFiniteBulk
