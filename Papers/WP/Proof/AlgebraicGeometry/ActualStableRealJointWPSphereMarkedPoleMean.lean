import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Integrable singularities in a punctured complex disk. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric MeasureTheory
open scoped Topology Real
open WP.Analysis.PlanarRegularity.Beltrami

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere


variable {q : ℂ → ℂ} {r : ℝ}

theorem punctured_mean (ha : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ q z)
    {z : ℂ} (hz : ‖z‖ < r / 2) (hn : z ≠ 0) :
    ‖z‖ ^ 2 * ‖q z‖ ≤ (4 / π) * ∫ w in ball z (‖z‖ / 2), ‖q w‖ := by
  let f := fun w => q (z + w)
  have hp := norm_pos_iff.mpr hn
  have h : DifferentiableOn ℂ f (closedBall 0 (‖z‖ / 2)) := by
    intro w hw
    have hw' := mem_closedBall_zero_iff.mp hw
    have h₀ : z + w ≠ 0 := by
      intro he
      have hh : z = -w := eq_neg_of_add_eq_zero_left he
      have ht : ‖z‖ = ‖w‖ := by rw [hh,norm_neg]
      linarith
    have hm : z + w ∈ ball (0 : ℂ) r :=
      mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
    have hd : DifferentiableAt ℂ (fun y => z + y) w := differentiableAt_id.const_add _
    exact ((ha (z + w) hm h₀).differentiableAt.comp w hd).differentiableWithinAt
  have he : (∫ w in ball z (‖z‖ / 2), q w) = volume.real (ball (0 : ℂ) (‖z‖ / 2)) • q z := by
    rw [← integral_indicator measurableSet_ball,← integral_add_left_eq_self _ z]
    have hh : (fun x => (ball z (‖z‖ / 2)).indicator q (z + x)) =
        (ball (0 : ℂ) (‖z‖ / 2)).indicator f := by
      funext x
      simp only [indicator,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero,f]
    rw [hh,integral_indicator measurableSet_ball,area_mean f h]
    simp [f]
  have hv : volume.real (ball (0 : ℂ) (‖z‖ / 2)) = (‖z‖ / 2) ^ 2 * π := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal]
    rfl
  have hu : ‖∫ w in ball z (‖z‖ / 2), q w‖ ≤ ∫ w in ball z (‖z‖ / 2), ‖q w‖ :=
    norm_integral_le_integral_norm _
  rw [he,hv,norm_smul,Real.norm_of_nonneg (by positivity)] at hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 / π))
  field_simp
  ring

theorem shrinking_integral (hr : 0 < r)
    (hi : IntegrableOn (fun z : ℂ => ‖q z‖) (ball 0 r)) :
    Tendsto (fun z : ℂ => ∫ w in ball z (‖z‖ / 2), ‖q w‖) (𝓝 0) (𝓝 0) := by
  let B := fun z : ℂ => ball z (‖z‖ / 2)
  have h₁ : Tendsto (fun z : ℂ => ‖z‖ / 2) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,zero_div] using
      (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.div_const 2
  have h₂ : Tendsto ((volume : Measure ℂ) ∘ B) (𝓝 0) (𝓝 0) := by
    simp only [Function.comp_def,B,Complex.volume_ball]
    have h := ENNReal.tendsto_ofReal ((h₁.pow 2).mul_const π)
    have hs (z : ℂ) := ENNReal.ofReal_pow (by positivity : 0 ≤ ‖z‖ / 2) 2
    simpa only [ENNReal.ofReal_mul (sq_nonneg _),hs,
      ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal,show (0 : ℝ)^2 = 0 by norm_num,
      zero_mul,ENNReal.ofReal_zero] using h
  apply ((hi.integrable_indicator measurableSet_ball).tendsto_setIntegral_nhds_zero h₂).congr'
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with z hz
  have h₃ : B z ⊆ ball (0 : ℂ) r := by
    intro w hw
    have ht := mem_ball.mp hw
    have hu := mem_ball.mp hz
    rw [dist_zero_right] at hu
    exact mem_ball.mpr ((dist_triangle _ z _).trans_lt (by rw [dist_zero_right]; linarith))
  rw [setIntegral_indicator measurableSet_ball,inter_eq_left.mpr h₃]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
