import Papers.WP.Proof.Spectral.Funnel.Energy.CriticalConstantProjection
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! A weak trial supported on at most half the surface retains positive
mass when the constant mode is subtracted. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ShortPantsResidual

open MeasureTheory Set WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

private theorem pants_indicator_norm (A : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A) :
    ‖indicatorConstLp (μ := ActualPDE.surfaceArea Γ) 2 hA (measure_ne_top _ _) (1 : ℂ)‖ =
      Real.sqrt ((ActualPDE.surfaceArea Γ).real A) := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    Real.sqrt_eq_rpow]
  norm_num

/-- The area estimate for constant subtraction applies to arbitrary L² vectors. -/
theorem pants_support_center_norm (w : ActualOperator.H Γ)
    (S : Set (ActualPDE.Surface Γ)) (hS : MeasurableSet S)
    (hSupport : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, x ∉ S → w x = 0)
    (hArea : 0 < (ActualPDE.surfaceArea Γ).real univ)
    (hsmall : 2 * (ActualPDE.surfaceArea Γ).real S ≤ (ActualPDE.surfaceArea Γ).real univ) :
    ‖w‖ ≤ 4 * ‖centerCapTrial (ActualOperator.oneL2 Γ) w‖ := by
  let μ := ActualPDE.surfaceArea Γ
  let c₀ := ActualOperator.oneL2 Γ
  let cS := indicatorConstLp (μ := μ) 2 hS (measure_ne_top _ _) (1 : ℂ)
  have hc₀ : c₀ = indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ) := by
    apply Lp.ext
    have hc := MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℂ))
    have hI : ⇑(indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ)) =ᵐ[μ]
        Set.univ.indicator (fun _ : ActualPDE.Surface Γ => (1 : ℂ)) := indicatorConstLp_coeFn
    exact hc.trans (by simpa only [indicator_univ] using hI.symm)
  have hNorm₀ : ‖c₀‖ = Real.sqrt (μ.real univ) :=
    hc₀ ▸ pants_indicator_norm Γ univ MeasurableSet.univ
  have hNormS : ‖cS‖ = Real.sqrt (μ.real S) := pants_indicator_norm Γ S hS
  have hNorm₀pos : 0 < ‖c₀‖ := hNorm₀.symm ▸ Real.sqrt_pos.2 hArea
  have hInner : inner ℂ c₀ w = inner ℂ cS w := by
    simp only [L2.inner_def, cS]
    apply integral_congr_ae
    have hI : ⇑(indicatorConstLp (μ := μ) 2 hS (measure_ne_top _ _) (1 : ℂ)) =ᵐ[μ]
        S.indicator (fun _ : ActualPDE.Surface Γ => (1 : ℂ)) := indicatorConstLp_coeFn
    have hC : ⇑c₀ =ᵐ[μ] fun _ : ActualPDE.Surface Γ => (1 : ℂ) := MemLp.coeFn_toLp (memLp_const _)
    filter_upwards [hSupport, hI, hC] with x hx hI hC
    by_cases h : x ∈ S
    · rw [hC, hI, indicator_of_mem h]
    · rw [hx h, inner_zero_right, inner_zero_right]
  let a : ℂ := inner ℂ c₀ w / ((‖c₀‖ : ℂ)^2)
  have hNorm : ‖a • c₀‖ ≤ Real.sqrt (μ.real S / μ.real univ) * ‖w‖ := by
    have hInnerNorm := norm_inner_le_norm (𝕜 := ℂ) cS w
    have hScalar : ‖a • c₀‖ = ‖inner ℂ c₀ w‖ / ‖c₀‖ := by
      rw [norm_smul]
      dsimp only [a]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      field_simp
    rw [hScalar, hInner, hNorm₀, Real.sqrt_div (measureReal_nonneg)]
    calc
      _ ≤ (‖cS‖ * ‖w‖) / Real.sqrt (μ.real univ) :=
        div_le_div_of_nonneg_right hInnerNorm (Real.sqrt_nonneg _)
      _ = _ := by rw [hNormS]; ring
  have hr : Real.sqrt (μ.real S / μ.real univ) ≤ 3 / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hArea).mpr ?_⟩
    change 2 * μ.real S ≤ μ.real univ at hsmall
    change 0 < μ.real univ at hArea
    linarith
  have hd := hNorm.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg w))
  rw [centerCapTrial_apply, Complex.ofReal_pow]
  change ‖w‖ ≤ 4 * ‖w - a • c₀‖
  linarith [norm_sub_norm_le w (a • c₀)]

end WP.V5.Spectral.ShortPantsResidual
