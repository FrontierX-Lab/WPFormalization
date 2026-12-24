import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyEscape

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

def expand (x : ℂ) (r : ℝ) (z : ℂ) := x + r * z

theorem Plot.expand_disk {x z : ℂ} {r : ℝ} {a : ℂ → Point X}
    (h : Plot a (expand x r z)) : Plot (fun w => a (expand x r w)) z := by
  obtain ⟨T,hT,j,b,hb,he⟩ := h
  have hd (w : ℂ) : AnalyticAt ℂ (expand x r) w := by unfold expand; fun_prop
  refine ⟨T,hT,j,fun y => b (expand x r y),?_,(hd z).continuousAt.eventually he⟩
  unfold AnalyticPoints RegularNear at *
  filter_upwards [(hd z).continuousAt.eventually hb] with y hy s
  exact (hy s).comp (hd y)

theorem expand_mem {x y z : ℂ} {r R : ℝ} (hr : 0 < r)
    (hz : z ∈ ball y R) : expand x r z ∈ ball (expand x r y) (R * r) := by
  rw [mem_ball,dist_eq_norm] at hz ⊢
  rw [expand,expand,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,mul_comm]
  exact mul_lt_mul_of_pos_right hz hr

theorem expand_zero {x z : ℂ} {r R : ℝ} (hr : 0 < r)
    (hz : z ∈ ball (0 : ℂ) R) : expand x r z ∈ ball x (R * r) := by
  simpa only [expand,mul_zero,add_zero] using expand_mem (x := x) hr hz

theorem unit_surj {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : y ∈ ball x r) :
    ∃ z ∈ ball (0 : ℂ) 1, expand x r z = y := by
  refine ⟨(y - x) / (r : ℂ),?_,?_⟩
  · rw [mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      div_lt_one hr]
    exact mem_ball_iff_norm.mp hy
  rw [expand,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  abel

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
