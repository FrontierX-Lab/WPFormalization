import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiReflect
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The normalized exterior reflection has only a simple principal part at infinity. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

private theorem analytic_slope_zero {F : ℂ → ℂ} (ha : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (dslope F 0) 0 := by
  have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp ha
  let U := {z | DifferentiableAt ℂ F z}
  have hu : U ∈ 𝓝 (0 : ℂ) := hd
  exact ((Complex.differentiableOn_dslope hu).mpr
    (show DifferentiableOn ℂ F U from fun _ hz =>
      DifferentiableAt.differentiableWithinAt hz)).analyticAt hu

theorem analytic_reflection (F : ℂ → ℂ) (ha : AnalyticAt ℂ F 0) (h₀ : F 0 = 0)
    (hd : deriv F 0 ≠ 0) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), conj (deriv F 0) * (conj (F (conj z)))⁻¹ - z⁻¹ = g z := by
  let W : ℂ → ℂ := conj ∘ F ∘ conj
  have hw : AnalyticAt ℂ W 0 := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using Complex.continuous_conj.continuousAt (x := (0 : ℂ))
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at ha ⊢
    exact (ht.eventually ha).mono fun _ h => differentiableAt_conj_conj_iff.mpr h
  let u := dslope W 0
  have hu : AnalyticAt ℂ u 0 := analytic_slope_zero hw
  have h₁ : u 0 = conj (deriv F 0) := by simp [u, dslope_same, W]
  have hn : u 0 ≠ 0 := by simpa [h₁] using hd
  let v : ℂ → ℂ := fun z => conj (deriv F 0) * (u z)⁻¹
  have hv : AnalyticAt ℂ v 0 := analyticAt_const.mul (hu.inv hn)
  have h₂ : v 0 = 1 := by
    dsimp only [v]
    rw [← h₁, mul_inv_cancel₀ hn]
  refine ⟨dslope v 0, analytic_slope_zero hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  have h₃ : u z = z⁻¹ * conj (F (conj z)) := by
    simp [u, dslope_of_ne _ hne, slope_def_module, W, h₀]
  rw [dslope_of_ne _ hne, slope_def_module, h₂, sub_zero, smul_eq_mul]
  dsimp only [v]
  rw [h₃, mul_inv_rev, inv_inv]
  field_simp

end WP.Analysis.PlanarRegularity.Beltrami
