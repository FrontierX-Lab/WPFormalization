import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

/-! The actual parabolic cutoff harmonic sum has the exact renormalized
limit across the full compact physical radius interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The harmonic sum at the true lower integer part, centered by the
unrounded logarithm, tends to the Euler–Mascheroni constant. -/
theorem tendsto_harmonic_floor_sub_log :
    Tendsto (fun x : ℝ => (harmonic ⌊x⌋₊:ℝ)-Real.log x) atTop (𝓝 Real.eulerMascheroniConstant) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Real.tendsto_harmonic_sub_log_add_one.comp tendsto_nat_floor_atTop)
    (Real.tendsto_harmonic_sub_log.comp tendsto_nat_floor_atTop)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    apply sub_le_sub_left
    apply Real.log_le_log (zero_lt_one.trans_le hx)
    exact (Nat.lt_floor_add_one x).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    apply sub_le_sub_left
    apply Real.log_le_log
    · exact_mod_cast Nat.floor_pos.mpr hx
    · exact Nat.floor_le (zero_le_one.trans hx)

/-- Renormalizing the original circumference cutoff by `log Y` produces
the exact logarithm of the physical displacement factor. -/
theorem tendsto_harmonic_scaled_floor_sub_log (c : ℝ) (hc : 0<c) :
    Tendsto (fun Y : ℝ => (harmonic ⌊c*Y⌋₊:ℝ)-Real.log Y) atTop
      (𝓝 (Real.eulerMascheroniConstant+Real.log c)) := by
  have h := ((tendsto_harmonic_floor_sub_log.comp (tendsto_id.const_mul_atTop hc))).add_const (Real.log c)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
  change (harmonic ⌊c*Y⌋₊:ℝ)-Real.log (c*Y)+Real.log c=_
  rw [Real.log_mul hc.ne' (zero_lt_one.trans_le hY).ne']
  ring

/-- Uniform bound for the normalized original harmonic cutoff, with the
logarithmic singularity isolated in its true radial factor. -/
theorem harmonic_scaled_floor_sub_log_norm_le (c Y : ℝ) (hc : 0<c) (hY : 1≤Y) :
    ‖(harmonic ⌊c*Y⌋₊:ℝ)-Real.log Y‖≤1+|Real.log c| := by
  have hYP : 0<Y := zero_lt_one.trans_le hY
  by_cases h : 1≤c*Y
  · have hlo := log_le_harmonic_floor (c*Y) (mul_pos hc hYP).le
    have hhi := harmonic_floor_le_one_add_log (c*Y) h
    rw [Real.log_mul hc.ne' hYP.ne'] at hlo hhi
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log c)],by linarith [le_abs_self (Real.log c)]⟩
  · have hlt : c*Y<1 := lt_of_not_ge h
    have hZ : ⌊c*Y⌋₊=0 := Nat.floor_eq_zero.mpr hlt
    have hlog : Real.log Y≤-Real.log c := by
      have hL : Real.log (c*Y)≤0 := Real.log_nonpos (mul_pos hc hYP).le hlt.le
      rw [Real.log_mul hc.ne' hYP.ne'] at hL
      linarith
    simp only [hZ,harmonic_zero,Rat.cast_zero,zero_sub,norm_neg,Real.norm_of_nonneg (Real.log_nonneg hY)]
    linarith only [hlog,neg_abs_le (Real.log c)]

/-- The normalized physical parabolic harmonic integral converges on
every bounded radius interval and retains the exact Euler constant. -/
theorem original_parabolic_harmonic_renormalized_limit
    (T : ℝ) (F : ℝ→ℝ) (hF : Measurable F)
    (M : ℝ) (hM : 0≤M) (hBound : ∀ r∈Icc (0:ℝ) T, ‖F r‖≤M) :
    Tendsto (fun Y : ℝ => ∫ r in Icc (0:ℝ) T,
      F r*((harmonic ⌊2*Y*Real.sinh (r/2)⌋₊:ℝ)-Real.log Y)) atTop
      (𝓝 (∫ r in Icc (0:ℝ) T,
        F r*(Real.eulerMascheroniConstant+Real.log (2*Real.sinh (r/2))))) := by
  let μ := (volume : Measure ℝ).restrict (Icc (0:ℝ) T)
  let c (r : ℝ) := 2*Real.sinh (r/2)
  let B := |Real.log (c T)|
  have hC (r : ℝ) (hr : 0<r) : 0<c r := mul_pos (by norm_num)
    (Real.sinh_pos_iff.mpr (div_pos hr (by norm_num)))
  have hL (r : ℝ) (hr : r∈Ioc (0:ℝ) T) : |Real.log (c r)|≤|Real.log r|+B := by
    have hcr : r≤c r := by
      have h := Real.self_le_sinh_iff.mpr (show (0:ℝ)≤r/2 from div_nonneg hr.1.le (by norm_num))
      dsimp only [c]
      linarith
    have hCT : c r≤c T := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hr.2 (by norm_num))
    have hl := Real.log_le_log hr.1 hcr
    have hu := Real.log_le_log (hC r hr.1) hCT
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log r),abs_nonneg (Real.log (c T))],
      by linarith [le_abs_self (Real.log (c T)),abs_nonneg (Real.log r)]⟩
  have hLog : Integrable Real.log μ := by
    have h := (intervalIntegral.intervalIntegrable_log' (a:=(0:ℝ)) (b:=T)).1
    change Integrable Real.log ((volume : Measure ℝ).restrict (Ioc (0:ℝ) T)) at h
    rw [restrict_Ioc_eq_restrict_Icc] at h
    exact h
  have hDom : Integrable (fun r => M*(1+‖Real.log r‖+B)) μ :=
    (((integrable_const (1:ℝ)).add hLog.norm).add (integrable_const B)).const_mul M
  have hSet : ∀ᵐ r ∂μ, r∈Ioc (0:ℝ) T := by
    change ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (0:ℝ) T), r∈Ioc (0:ℝ) T
    rw [←restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have hMeas : ∀ᶠ Y : ℝ in atTop, AEStronglyMeasurable
      (fun r => F r*((harmonic ⌊2*Y*Real.sinh (r/2)⌋₊:ℝ)-Real.log Y)) μ :=
    Eventually.of_forall fun Y => (hF.mul (((measurable_of_countable (fun n : ℕ =>
      (harmonic n:ℝ))).comp (Nat.measurable_floor.comp (by fun_prop))).sub measurable_const)).aestronglyMeasurable
  have hMajor : ∀ᶠ Y : ℝ in atTop, ∀ᵐ r ∂μ,
      ‖F r*((harmonic ⌊2*Y*Real.sinh (r/2)⌋₊:ℝ)-Real.log Y)‖ ≤ M*(1+‖Real.log r‖+B) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    filter_upwards [hSet] with r hr
    rw [show 2*Y*Real.sinh (r/2)=c r*Y by dsimp [c]; ring,norm_mul]
    exact mul_le_mul (hBound r ⟨hr.1.le,hr.2⟩)
      ((harmonic_scaled_floor_sub_log_norm_le _ _ (hC _ hr.1) hY).trans
        (by rw [Real.norm_eq_abs]; linarith [hL r hr])) (norm_nonneg _) hM
  have hLim : ∀ᵐ r ∂μ, Tendsto
      (fun Y : ℝ => F r*((harmonic ⌊2*Y*Real.sinh (r/2)⌋₊:ℝ)-Real.log Y)) atTop
      (𝓝 (F r*(Real.eulerMascheroniConstant+Real.log (c r)))) := by
    filter_upwards [hSet] with r hr
    simp_rw [show ∀ Y : ℝ, 2*Y*Real.sinh (r/2)=c r*Y by intro Y; dsimp [c]; ring]
    exact (tendsto_harmonic_scaled_floor_sub_log _ (hC _ hr.1)).const_mul _
  exact tendsto_integral_filter_of_dominated_convergence _ hMeas hMajor hDom hLim

end WP.V5.Stage1.RegularizedHeat
