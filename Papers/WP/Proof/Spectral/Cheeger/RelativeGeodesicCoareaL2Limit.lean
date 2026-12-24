import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

/-! Square mass and centered square mass are continuous in the actual L² norm. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem l2_square_mass_eq {f : X → ℂ} (hf : MemLp f 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_toLp,
    ← ENNReal.rpow_natCast,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable, eLpNorm',
    ← ENNReal.rpow_mul]
  norm_num only [ENNReal.toReal_ofNat, Nat.cast_two, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  change ‖f x‖ₑ ^ (2 : ℕ) = ‖f x‖ₑ ^ ((2 : ℕ) : ℝ)
  exact (ENNReal.rpow_natCast _ _).symm

theorem tendsto_toLp_of_l2_square_error {f : X → ℂ} (hf : MemLp f 2 μ)
    {fs : ℕ → X → ℂ} (hfs : ∀ n, MemLp (fs n) 2 μ)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖fs n x - f x‖ ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hfs n).toLp (fs n)) atTop (𝓝 (hf.toLp f)) := by
  have heq n : (∫⁻ x, ENNReal.ofReal (‖fs n x - f x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖(hfs n).toLp (fs n) - hf.toLp f‖ ^ 2) := by
    change (∫⁻ x, ENNReal.ofReal (‖(fs n - f) x‖ ^ 2) ∂μ) = _
    rw [l2_square_mass_eq μ ((hfs n).sub hf), MemLp.toLp_sub]
  simp_rw [heq] at h
  have h' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  change Tendsto (fun n => (ENNReal.ofReal (‖(hfs n).toLp (fs n) - hf.toLp f‖ ^ 2)).toReal)
    atTop (𝓝 (0 : ℝ≥0∞).toReal) at h'
  have hsq : Tendsto (fun n => ‖(hfs n).toLp (fs n) - hf.toLp f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] using h'
  have hnorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  change Tendsto (fun n => Real.sqrt (‖(hfs n).toLp (fs n) - hf.toLp f‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hnorm
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero, dist_eq_norm] using hnorm

theorem l2_square_mass_tendsto {f : X → ℂ} (hf : MemLp f 2 μ)
    {fs : ℕ → X → ℂ} (hfs : ∀ n, MemLp (fs n) 2 μ)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖fs n x - f x‖ ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖fs n x‖ ^ 2) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ)) := by
  simp_rw [l2_square_mass_eq μ (hfs _), l2_square_mass_eq μ hf]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((tendsto_toLp_of_l2_square_error μ hf hfs h).norm).pow 2)

section Centered

variable [IsFiniteMeasure μ]

private def l2ConstantOne : Lp ℂ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℂ)

private theorem l2ConstantOne_coe : (l2ConstantOne μ : X → ℂ) =ᵐ[μ] (fun _ => 1) := by
  simpa only [l2ConstantOne, indicator_univ] using
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ univ) (c := (1 : ℂ)))

private def l2Centered (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  v - (((μ.real univ)⁻¹ • inner ℂ (l2ConstantOne μ) v) : ℂ) • l2ConstantOne μ

private theorem continuous_l2Centered : Continuous (l2Centered μ) := by
  unfold l2Centered
  apply continuous_id.sub
  have hInner : Continuous (fun v : Lp ℂ 2 μ => inner ℂ (l2ConstantOne μ) v) :=
    continuous_const.inner continuous_id
  have hmean : Continuous (fun v : Lp ℂ 2 μ => (μ.real univ)⁻¹ • inner ℂ (l2ConstantOne μ) v) :=
    (continuous_const : Continuous (fun _ : Lp ℂ 2 μ => (μ.real univ)⁻¹)).smul hInner
  exact hmean.smul continuous_const

private theorem l2Centered_toLp {f : X → ℂ} (hf : MemLp f 2 μ) :
    l2Centered μ (hf.toLp f) =
      (hf.sub (memLp_const (⨍ y, f y ∂μ))).toLp (fun x => f x - (⨍ y, f y ∂μ)) := by
  have hmean : ((μ.real univ)⁻¹ • inner ℂ (l2ConstantOne μ) (hf.toLp f) : ℂ) =
      (⨍ y, f y ∂μ) := by
    rw [l2ConstantOne, L2.inner_indicatorConstLp_one, setIntegral_univ, average_eq,
      integral_congr_ae hf.coeFn_toLp]
  rw [l2Centered, hmean]
  let c := ⨍ y, f y ∂μ
  let hC : MemLp (fun _ : X => c) 2 μ := memLp_const c
  change hf.toLp f - c • l2ConstantOne μ =
    (hf.sub hC).toLp (f - fun _ => c)
  rw [MemLp.toLp_sub hf hC]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (⨍ y, f y ∂μ) (l2ConstantOne μ), l2ConstantOne_coe μ,
    hC.coeFn_toLp] with x hsmul hone hconst
  rw [hsmul, Pi.smul_apply, hone, hconst, smul_eq_mul, mul_one]

theorem l2_centered_square_mass_tendsto {f : X → ℂ} (hf : MemLp f 2 μ)
    {fs : ℕ → X → ℂ} (hfs : ∀ n, MemLp (fs n) 2 μ)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖fs n x - f x‖ ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖fs n x - (⨍ y, fs n y ∂μ)‖ ^ 2) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (‖f x - (⨍ y, f y ∂μ)‖ ^ 2) ∂μ)) := by
  have hid {g : X → ℂ} (hg : MemLp g 2 μ) :
      (∫⁻ x, ENNReal.ofReal (‖g x - (⨍ y, g y ∂μ)‖ ^ 2) ∂μ) =
        ENNReal.ofReal (‖l2Centered μ (hg.toLp g)‖ ^ 2) := by
    rw [l2Centered_toLp μ hg]
    exact l2_square_mass_eq μ (hg.sub (memLp_const _))
  simp_rw [hid (hfs _), hid hf]
  have hlim := (continuous_l2Centered μ).continuousAt.tendsto.comp
    (tendsto_toLp_of_l2_square_error μ hf hfs h)
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.norm.pow 2)

end Centered

end WP.Spectral.RelativeGeodesic
