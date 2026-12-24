import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistLogBound

/-! Uniform Euclidean subdiscs about separation witnesses in a hyperbolic waist tube. -/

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

def tubeStep (d : ℝ) := (1 - Real.exp (-d)) / 4
def tubeInner (d : ℝ) := Real.log (tubeStep d / 2 + 1)

theorem tube_step_pos {d : ℝ} (hd : 0 < d) : 0 < tubeStep d :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))) (by norm_num)

theorem tube_inner_pos {d : ℝ} (hd : 0 < d) : 0 < tubeInner d :=
  Real.log_pos (lt_add_of_pos_left _ (half_pos (tube_step_pos hd)))

theorem tube_disk {d : ℝ} (hd : 0 < d) {x y : ℍ} (hy : y ∈ ball x (tubeInner d)) :
    let r := x.im * tubeStep d
    (x : ℂ) ∈ ball (y : ℂ) (r / 2) ∧
      ball (y : ℂ) (2 * r) ⊆ ((↑) : ℍ → ℂ) '' ball x d := by
  let r := x.im * tubeStep d
  have he := tube_step_pos hd
  have hr : 0 < r := mul_pos x.im_pos he
  have hf : dist (y : ℂ) x < r / 2 := by
    have ht := Real.exp_lt_exp.mpr (mem_ball.mp hy)
    rw [tubeInner,Real.exp_log (by positivity)] at ht
    refine (dist_coe_le y x).trans_lt ?_
    unfold r
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (by linarith) x.im_pos
  refine ⟨mem_ball.mpr ((_root_.dist_comm _ _).trans_lt hf),?_⟩
  intro a ha
  rw [image_coe_ball,mem_ball]
  refine (_root_.dist_triangle a (x : ℂ) _).trans_lt ?_
  have hx : dist a (x : ℂ) < x.im * (1 - Real.exp (-d)) := by
    have h := mem_ball.mp ha
    have h₀ : x.im * (1 - Real.exp (-d)) = 4 * r := by
      unfold r tubeStep
      ring
    rw [h₀]
    linarith [_root_.dist_triangle a (y : ℂ) x]
  rw [dist_self_center]
  rw [← Real.cosh_sub_sinh] at hx
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
