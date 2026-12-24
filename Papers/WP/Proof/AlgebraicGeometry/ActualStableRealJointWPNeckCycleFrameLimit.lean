import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Agreement of period corrections at the limit of contracting orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem mean_bound {f : ℝ → ℝ} (hf : Continuous f) {k : ℝ} (hk : 0 < k)
    {ε : ℝ} (hd : ∀ a, ‖f a - f 0‖ ≤ ε) :
    ‖(∫ a in (0 : ℝ)..k, f a) / k - f 0‖ ≤ ε := by
  have he : (∫ a in (0 : ℝ)..k, f a) / k - f 0 =
      (∫ a in (0 : ℝ)..k, f a - f 0) / k := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ hk.ne']
  rw [he,norm_div,Real.norm_eq_abs k,abs_of_pos hk,div_le_iff₀ hk]
  simpa only [sub_zero,abs_of_pos hk] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := k)
      (f := fun t => f t - f 0) (fun t _ => hd t)

theorem centered_tendsto {Y : Type} [TopologicalSpace Y] {x : Y}
    {I : Type*} {l : Filter I} {b : I → ℝ → Y} {z q g : Y → ℂ} {B C : I → ℝ}
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hn : g x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, q y = g y * z y)
    (h : ∀ᶠ i in l, Continuous (b i) ∧ Centered (b i) z (B i) ∧ Centered (b i) q (C i))
    (hb : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ a, b i a ∈ U) :
    Tendsto (fun i => C i - B i) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := frame_log hg hn
  let f := fun y => (R y).im / (2 * Real.pi)
  have hf : ContinuousAt f x :=
    (Complex.continuous_im.continuousAt.comp hR.self_of_nhds.1).div_const _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ : ∀ᶠ y in 𝓝 x, ContinuousAt R y ∧ q y = Complex.exp (R y) * z y ∧
      dist (f y) (f x) < ε / 3 := by
    filter_upwards [hR,he,hf.eventually (ball_mem_nhds _ (by positivity : 0 < ε / 3))]
      with y hy hy' hd
    exact ⟨hy.1,by rw [hy.2,hy'],hd⟩
  filter_upwards [h,hb _ h₀] with i hi hi'
  obtain ⟨k,hk,_,hc⟩ :=
    hi.2.1.change_frame hi.2.2 hi.1 (fun a => ⟨(hi' a).1,(hi' a).2.1⟩)
  have hc' : Continuous (f ∘ b i) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hr : ContinuousAt (R ∘ b i) a := (hi' a).1.comp hi.1.continuousAt
    exact (Complex.continuous_im.continuousAt.comp hr).div_const _
  rw [dist_zero_right,hc]
  refine lt_of_le_of_lt (mean_bound hc' hk (ε := 2 * ε / 3) ?_) (by linarith)
  intro a
  rw [← dist_eq_norm,comp_apply,comp_apply]
  have hh := dist_triangle_right (f (b i a)) (f (b i 0)) (f x)
  linarith [(hi' a).2.2,(hi' 0).2.2]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
