import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDifferentiate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourIntegral

/-! Directional derivatives of the square and the signed plane Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open MeasureTheory
open scoped Real ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s



theorem square_direction (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (b : ℂ) :
    dir b (dir b (fun w => f w ^ 2)) x = 2 * (dir b f x ^ 2 + f x * dir b (dir b f) x) := by
  have he : dir b (fun w => f w ^ 2) =ᶠ[𝓝 x] fun w => 2 * (f * dir b f) w := by
    filter_upwards [hf] with y hy
    have h := (hy.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (fun w => f w ^ 2) y b = _
    simp only [sq]
    change fderiv ℝ (f * f) y b = _
    simp [dir, (h.mul h).fderiv]
    ring
  have h := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h' : ContDiffAt ℝ ∞ (dir b f) x :=
    (hf.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd := (h'.differentiableAt (by simp)).hasFDerivAt
  have hm := h.mul hd
  change fderiv ℝ _ x b = _
  rw [he.fderiv_eq, fderiv_const_mul hm.differentiableAt, hm.fderiv]
  simp [dir]
  ring

theorem plane_lap (hf : ContDiffAt ℝ ∞ f x) :
    -(4 * π) * Plane.dd f x = Δ f x := by
  have hs : Radial.J 1 = Complex.I := mul_one _
  have ht : Radial.J Complex.I = -1 := Complex.I_mul_I
  rw [Plane.dd, hessian, hs, ht, second_dir hf, second_dir hf, map_neg, planar hf,
    second_dir hf, second_dir hf]
  field_simp
  ring


theorem square_base_lap (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b : E)
    {z : ℂ} (hz : z ∈ ball 0 r) (hn : z ≠ 0) :
    let v := fun z => baseDir b u (a, z)
    2 * ((dir 1 v z)^2 + (dir Complex.I v z)^2) ≤ -(4 * π) * Plane.dd (fun w => v w ^ 2) z := by
  let v := fun z => baseDir b u (a, z)
  have hv : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ v w := by
    have h := hu.base b a (mem_closedBall_self hr.le) z (ball_subset_closedBall hz) hn
    have ht : Tendsto (fun w => (a, w)) (𝓝 z) (𝓝 (a, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h] with w hw
    exact hw.comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hl : Δ v z = 4 * Real.exp (u (a, z)) * v z := by
    simpa only [Pi.zero_apply, add_zero, leafLap, v] using
      complete_linearized hu hc b a (mem_ball_self hr) z hz hn
  rw [planar hv.self_of_nhds] at hl
  have hsq : ContDiffAt ℝ ∞ (fun w => v w ^ 2) z := hv.self_of_nhds.pow 2
  change 2 * (dir 1 v z ^ 2 + dir Complex.I v z ^ 2) ≤ _
  rw [plane_lap hsq, planar hsq, square_direction hv 1, square_direction hv Complex.I]
  nlinarith only [congrArg (fun y => v z * y) hl, mul_nonneg
    (Real.exp_pos (u (a, z))).le (sq_nonneg (v z))]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
