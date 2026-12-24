import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable
import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheegerCenteredMass
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Subadditivity of the literal pointwise slope and stability of the
centered L¹ estimate under simultaneous mass and slope approximation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open scoped ENNReal NNReal _root_.Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The centered pointwise slope is subadditive. A common smaller ball
works for both of the original shrinking-ball bounds. -/
theorem localSlope_add_le (f g : X → ℝ) (x : X) :
    localSlope (f + g) x ≤ localSlope f x + localSlope g x := by
  by_cases hF : localSlope f x = ⊤
  · simp [hF]
  by_cases hG : localSlope g x = ⊤
  · simp [hG]
  let a := (localSlope f x).toReal
  let b := (localSlope g x).toReal
  have hbnd (e : ℝ) (he : 0 < e) :
      localSlope (f + g) x ≤ ENNReal.ofReal (a + b + 2 * e) := by
    have hfa : localSlope f x < ENNReal.ofReal (a + e) := by
      rw [← ENNReal.ofReal_toReal hF]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [a]; positivity)).mpr
        (lt_add_of_pos_right a he)
    have hgb : localSlope g x < ENNReal.ofReal (b + e) := by
      rw [← ENNReal.ofReal_toReal hG]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [b]; positivity)).mpr
        (lt_add_of_pos_right b he)
    obtain ⟨r, hr⟩ := iInf_lt_iff.mp hfa
    obtain ⟨s, hs⟩ := iInf_lt_iff.mp hgb
    unfold localSlope
    refine (iInf_le _ ⟨min r.val s.val, lt_min r.property s.property⟩).trans ?_
    apply iSup_le
    intro y
    let yr : {p : X // p ≠ x ∧ dist p x < r.val} :=
      ⟨y.val, y.property.1, y.property.2.trans_le (min_le_left _ _)⟩
    let ys : {p : X // p ≠ x ∧ dist p x < s.val} :=
      ⟨y.val, y.property.1, y.property.2.trans_le (min_le_right _ _)⟩
    have hf := (le_iSup (fun p : {p : X // p ≠ x ∧ dist p x < r.val} =>
      ENNReal.ofReal (|f p.val - f x| / dist p.val x)) yr).trans hr.le
    have hg := (le_iSup (fun p : {p : X // p ≠ x ∧ dist p x < s.val} =>
      ENNReal.ofReal (|g p.val - g x| / dist p.val x)) ys).trans hs.le
    have heq : (f y.val + g y.val) - (f x + g x) = (f y.val - f x) + (g y.val - g x) := by ring
    simp only [Pi.add_apply]
    rw [heq]
    calc
      _ ≤ ENNReal.ofReal ((|f y.val - f x| + |g y.val - g x|) / dist y.val x) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_le _ _) dist_nonneg)
      _ = ENNReal.ofReal (|f y.val - f x| / dist y.val x) +
          ENNReal.ofReal (|g y.val - g x| / dist y.val x) := by
        rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (a + e) + ENNReal.ofReal (b + e) := add_le_add hf hg
      _ = ENNReal.ofReal (a + b + 2 * e) := by
        rw [← ENNReal.ofReal_add (by dsimp [a]; positivity) (by dsimp [b]; positivity)]
        congr 1
        ring
  have hc : Continuous (fun e : ℝ => ENNReal.ofReal (a + b + 2 * e)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (a + b + 2 * e)) (𝓝[>] 0)
      (𝓝 (localSlope f x + localSlope g x)) := by
    have heq : ENNReal.ofReal (a + b + 2 * (0 : ℝ)) = localSlope f x + localSlope g x := by
      simp only [mul_zero, add_zero]
      rw [ENNReal.ofReal_add (by dsimp [a]; positivity) (by dsimp [b]; positivity)]
      exact congrArg₂ (· + ·) (ENNReal.ofReal_toReal hF) (ENNReal.ofReal_toReal hG)
    simpa only [heq] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e he
  exact hbnd e he

/-- A centered L¹ slope estimate persists when the test values converge
in L¹ and the squared slopes of their differences vanish in L¹. -/
theorem centeredL1Mass_bound_of_slope_approximation
    (μ : Measure X) [IsFiniteMeasure μ] {h : ℝ≥0∞} (hh : h ≠ ⊤)
    {f : X → ℝ} (hf : Continuous f) (fs : ℕ → X → ℝ) (hfs : ∀ n, Continuous (fs n))
    (hmass : Tendsto (fun n => ∫⁻ x, ‖f x - fs n x‖ₑ ∂μ) atTop (𝓝 0))
    (henergy : Tendsto (fun n => ∫⁻ x, localSlope (fs n - f) x ^ (2 : ℕ) ∂μ) atTop (𝓝 0))
    (hTest : ∀ n, h * centeredL1Mass μ (fs n) ≤ ∫⁻ x, localSlope (fs n) x ∂μ) :
    h * centeredL1Mass μ f ≤ ∫⁻ x, localSlope f x ∂μ := by
  let err n := ∫⁻ x, ‖f x - fs n x‖ₑ ∂μ
  let e n := ∫⁻ x, localSlope (fs n - f) x ^ (2 : ℕ) ∂μ
  let slope := ∫⁻ x, localSlope f x ∂μ
  let size := μ univ ^ (1 / 2 : ℝ)
  have hsq (n : ℕ) : (∫⁻ x, localSlope (fs n - f) x ∂μ) ≤ e n ^ (1 / 2 : ℝ) * size := by
    have hm : AEMeasurable (localSlope (fs n - f)) μ :=
      (measurable_localSlope_of_continuous _ ((hfs n).sub hf)).aemeasurable
    simpa only [e, size, Pi.mul_apply, mul_one, ENNReal.one_rpow, one_pow, lintegral_const, one_mul,
      ENNReal.rpow_ofNat] using (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        Real.HolderConjugate.two_two hm (aemeasurable_const (b := (1 : ℝ≥0∞))))
  have hslope (n : ℕ) : (∫⁻ x, localSlope (fs n) x ∂μ) ≤ slope + e n ^ (1 / 2 : ℝ) * size := by
    have hs : Measurable (localSlope (fs n - f)) :=
      measurable_localSlope_of_continuous _ ((hfs n).sub hf)
    have hsum : f + (fs n - f) = fs n := by abel
    calc
      _ ≤ ∫⁻ x, (localSlope f x + localSlope (fs n - f) x) ∂μ :=
        lintegral_mono fun x => by simpa only [hsum] using localSlope_add_le f (fs n - f) x
      _ = slope + (∫⁻ x, localSlope (fs n - f) x ∂μ) := lintegral_add_right _ hs
      _ ≤ _ := add_le_add le_rfl (hsq n)
  have ht (n : ℕ) : h * (centeredL1Mass μ f - err n) ≤ slope + e n ^ (1 / 2 : ℝ) * size :=
    ((mul_le_mul_of_nonneg_left (centeredL1Mass_sub_error_le μ hf.measurable (hfs n).measurable)
      (show 0 ≤ h from bot_le)).trans (hTest n)).trans (hslope n)
  have hleft : Tendsto (fun n => h * (centeredL1Mass μ f - err n)) atTop
      (𝓝 (h * centeredL1Mass μ f)) := by
    have hSub : Tendsto (fun n => centeredL1Mass μ f - err n) atTop (𝓝 (centeredL1Mass μ f)) := by
      have hP : Tendsto (fun n => (centeredL1Mass μ f, err n)) atTop
          (𝓝 (centeredL1Mass μ f, 0)) := tendsto_const_nhds.prodMk_nhds hmass
      have hsub := (ENNReal.tendsto_sub (Or.inr ENNReal.zero_ne_top)).comp hP
      change Tendsto (fun n => centeredL1Mass μ f - err n) atTop
        (𝓝 (centeredL1Mass μ f - 0)) at hsub
      simpa only [tsub_zero] using hsub
    exact (ENNReal.continuous_const_mul hh).continuousAt.tendsto.comp hSub
  have hrpow : Tendsto (fun n => e n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hp : Continuous (fun s : ℝ≥0∞ => s ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    have hpz := (hp.tendsto 0).comp henergy
    change Tendsto (fun n => e n ^ (1 / 2 : ℝ)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) at hpz
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hpz
  have hsize : size ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hright : Tendsto (fun n => slope + e n ^ (1 / 2 : ℝ) * size) atTop (𝓝 slope) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const hrpow (Or.inr hsize))
  exact le_of_tendsto_of_tendsto' hleft hright ht

end WP.Spectral.RelativeGeodesic
