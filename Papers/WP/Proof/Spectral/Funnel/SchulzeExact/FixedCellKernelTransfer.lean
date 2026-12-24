import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FixedCellZeroExtension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The zero extension of the true active period between the fixed
signed rows and the actual model has the literal restriction adjoint. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

variable {X : Type*} [MeasurableSpace X]

/-- The adjoint of measured zero extension is restriction to the same
actual active period, including at the cusp opening. -/
theorem fixed_cell_zero_extension_adjoint_readout
    (μ : Measure X) (V : Set X) (hV : MeasurableSet V)
    (I : Lp ℂ 2 (μ.restrict V) →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hI : ∀ f : Lp ℂ 2 (μ.restrict V), I f =ᵐ[μ] V.indicator f)
    (g : Lp ℂ 2 μ) :
    I.toContinuousLinearMap.adjoint g =ᵐ[μ.restrict V] g := by
  have hP : MemLp g 2 (μ.restrict V) := (Lp.memLp g).mono_measure Measure.restrict_le_self
  have hEq : I.toContinuousLinearMap.adjoint g = hP.toLp g := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    change (∫ x, inner ℂ (I v x) (g x) ∂μ) =
      ∫ x in V, inner ℂ (v x) (hP.toLp g x) ∂μ
    have hLeft : (∫ x, inner ℂ (I v x) (g x) ∂μ) =
        ∫ x in V, inner ℂ (v x) (g x) ∂μ := by
      rw [← integral_indicator hV]
      apply integral_congr_ae
      filter_upwards [hI v] with x hx
      rw [hx]
      by_cases h : x ∈ V
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]
    exact hLeft.trans (integral_congr_ae (hP.coeFn_toLp.mono (fun x hx => congrArg (inner ℂ (v x)) hx.symm)))
  rw [hEq]
  exact hP.coeFn_toLp

/-- The signed-cell row already vanishes on the inactive area. Thus
restriction followed by zero extension recovers the same exact
original physical row, with no choice of an alternate model. -/
theorem fixed_cell_zero_extension_adjoint_recover
    (μ : Measure X) (V : Set X) (hV : MeasurableSet V)
    (I : Lp ℂ 2 (μ.restrict V) →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hI : ∀ f : Lp ℂ 2 (μ.restrict V), I f =ᵐ[μ] V.indicator f)
    (g : Lp ℂ 2 μ) (hg : ∀ᵐ x ∂μ, x ∉ V → g x = 0) :
    I (I.toContinuousLinearMap.adjoint g) = g := by
  have hR := fixed_cell_zero_extension_adjoint_readout μ V hV I hI g
  rw [Filter.EventuallyEq,ae_restrict_iff' hV] at hR
  apply Lp.ext
  filter_upwards [hI (I.toContinuousLinearMap.adjoint g),hR,hg] with x h₁ h₂ h₃
  rw [h₁]
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx,h₂ hx]
  · rw [indicator_of_notMem hx,h₃ hx]

end WP.V5.Spectral.SchulzeExact
