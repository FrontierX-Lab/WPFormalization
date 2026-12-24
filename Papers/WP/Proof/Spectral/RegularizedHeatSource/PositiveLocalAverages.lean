import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! A positive normalized compact local test detects the pointwise value
of each continuous wave and of the continuous Abel kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The average of a continuous row against shrinking positive unit-mass
tests tends to its actual value at the center. -/
theorem positive_local_test_tendsto_value
    {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X)
    (x : X) (ρ : ℕ→X→ℝ) (hρ : ∀ n, Integrable (ρ n) μ)
    (hPos : ∀ n y, 0≤ρ n y) (hOne : ∀ n, (∫ y,ρ n y ∂μ)=1)
    (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hSupport : ∀ n, Function.support (ρ n)⊆Metric.ball x (δ n))
    (F : X→E) (hF : ContinuousAt F x)
    (hInt : ∀ n, Integrable (fun y => ρ n y • F y) μ) :
    Tendsto (fun n => ∫ y,ρ n y • F y ∂μ) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hNear⟩ := Metric.continuousAt_iff.mp hF (ε/2) (half_pos hε)
  have hSmall := (tendsto_order.mp hδ).2 d hd
  filter_upwards [hSmall] with n hn
  rw [dist_eq_norm,←show (∫ y,ρ n y • F x ∂μ)=F x from by
    rw [integral_smul_const,hOne n,one_smul],←integral_sub (hInt n) ((hρ n).smul_const _) ]
  have hBound : ∀ y, ‖ρ n y • F y-ρ n y • F x‖≤(ε/2)*ρ n y := by
    intro y
    by_cases hy : ρ n y=0
    · simp [hy]
    have hdy := (hSupport n hy : dist y x < δ n)
    have hFY := hNear (hdy.trans hn)
    rw [dist_eq_norm] at hFY
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (hPos n y),mul_comm]
    exact mul_le_mul_of_nonneg_right hFY.le (hPos n y)
  have hI := norm_integral_le_of_norm_le ((hρ n).const_mul (ε/2)) (ae_of_all _ hBound)
  rw [integral_const_mul,hOne n,mul_one] at hI
  exact hI.trans_lt (half_lt_self hε)

end WP.V5.Stage1.RegularizedHeat
