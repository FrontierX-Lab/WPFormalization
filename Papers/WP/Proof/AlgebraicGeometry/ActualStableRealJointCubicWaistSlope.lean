import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistBall

/-! Logarithmic slope measured in the hyperbolic metric with an explicit marking scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

open scoped UpperHalfPlane
open UpperHalfPlane

theorem tube_log_slope {x : ℍ} {d R D : ℝ} (hd : 0 < d) (hR : 0 < R) (hD : 0 < D)
    (hf : ∀ w ∈ ball x d, AnalyticAt ℂ f ↑w)
    (hn : ∀ w ∈ ball x d, f ↑w ≠ 0)
    (hb : ∀ w ∈ ball x d, ‖f ↑w‖ < 2 * R)
    (hw : ∃ y ∈ ball x (tubeInner d), D / 2 < ‖f ↑y‖) :
    x.im * ‖deriv f (x : ℂ) / f ↑x‖ ≤
      12 * Real.log (4 * R / D) / tubeStep d := by
  obtain ⟨y,hy,he⟩ := hw
  obtain ⟨hx,hs⟩ := tube_disk hd hy
  let r := x.im * tubeStep d
  let A := ((2 * R : ℝ) : ℂ)
  let F := fun z => f z / A
  have hA : ‖A‖ = 2 * R := by
    rw [show A = ((2 * R : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have h₀ : A ≠ 0 := norm_pos_iff.mp (hA.symm ▸ (by positivity : 0 < 2 * R))
  have ht := tube_step_pos hd
  have h₁ := x.im_pos
  have hr : 0 < r := mul_pos h₁ ht
  have ha : DifferentiableOn ℂ F (ball (y : ℂ) (2 * r)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hs hz
    exact ((hf w hw).differentiableAt.div_const _).differentiableWithinAt
  have h₂ (z : ℂ) (hz : z ∈ ball (y : ℂ) (2 * r)) : F z ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := hs hz
    exact div_ne_zero (hn w hw) h₀
  have h₃ (z : ℂ) (hz : z ∈ ball (y : ℂ) (2 * r)) : ‖F z‖ < 1 := by
    obtain ⟨w,hw,rfl⟩ := hs hz
    rw [show F w = f w / A from rfl,norm_div,hA,div_lt_one (by positivity)]
    exact hb w hw
  have hh := waist_log_bound hr ha h₂ h₃ hx
  have hfx := (hf x (mem_ball_self hd)).differentiableAt
  have h₄ : deriv F ↑x / F ↑x = deriv f ↑x / f ↑x := by
    rw [show deriv F ↑x = deriv f ↑x / A from (hfx.hasDerivAt.div_const _).deriv]
    unfold F
    field_simp
  have h₅ : -Real.log ‖F y‖ ≤ Real.log (4 * R / D) := by
    rw [← Real.log_inv,show F y = f y / A from rfl,norm_div,hA,inv_div]
    have ht' : 0 < ‖f y‖ := by linarith
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ ht' hD]
    nlinarith [mul_lt_mul_of_pos_left he hR]
  rw [h₄,le_div_iff₀ hr] at hh
  rw [le_div_iff₀ ht]
  unfold r at hh
  rw [mul_comm x.im,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left h₅ (by norm_num))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
