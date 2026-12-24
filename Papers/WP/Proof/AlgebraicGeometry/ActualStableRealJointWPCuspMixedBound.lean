import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGreenOff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourResidual

/-! Real two-jet bounds for the mixed complex Hessian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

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


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


variable {p : E × ℂ}
local notation "Z₀" => (ver E 1, ver E Complex.I)


theorem rd_twice_off (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b c : E × ℂ) :
    rd b (rd c (asComplex u)) p = dir b (dir c u) p := by
  have he : rd c (asComplex u) =ᶠ[𝓝 p] asComplex (dir c u) :=
    h.mono fun _ ht => rd_real ht _
  rw [← rd_real (smooth_direction h.self_of_nhds c) b]
  exact congrArg (fun L : E × ℂ →L[ℝ] ℂ => L b) he.fderiv_eq

theorem mixed_bound (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b c d e : E × ℂ) :
    ‖mixed (b,c) (d,e) (asComplex u) p‖ ≤
      (‖dir b (dir d u) p‖ + ‖dir c (dir e u) p‖ +
      (‖dir b (dir e u) p‖ + ‖dir c (dir d u) p‖)) / 4 := by
  rw [expansion (asComplex_smooth h.self_of_nhds), norm_div]
  simp only [rd_twice_off h]
  have he : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Complex.norm_real] using norm_add_le
      ((dir b (dir d u) p : ℝ) : ℂ) ((dir c (dir e u) p : ℝ) : ℂ)
  rw [norm_mul, Complex.norm_I, one_mul]
  simpa only [Complex.norm_real] using norm_sub_le
    ((dir b (dir e u) p : ℝ) : ℂ) ((dir c (dir d u) p : ℝ) : ℂ)

theorem mixed_square_bound (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b c d e : E × ℂ) :
    ‖mixed (b,c) (d,e) (asComplex u) p‖ ^ 2 ≤
      (dir b (dir d u) p) ^ 2 + (dir c (dir e u) p) ^ 2 +
      ((dir b (dir e u) p) ^ 2 + (dir c (dir d u) p) ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (mixed_bound h b c d e) 2).trans ?_
  have aux (x y z w : ℝ) :
      ((‖x‖ + ‖y‖ + (‖z‖ + ‖w‖)) / 4) ^ 2 ≤ x^2 + y^2 + (z^2 + w^2) := by
    have t (i j : ℝ) : (i + j) ^ 2 ≤ 2 * (i^2 + j^2) := by
      nlinarith [sq_nonneg (i - j)]
    have h₁ := t (‖x‖ + ‖y‖) (‖z‖ + ‖w‖)
    have h₂ := t ‖x‖ ‖y‖
    have h₃ := t ‖z‖ ‖w‖
    simp only [Real.norm_eq_abs, sq_abs] at *
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  exact aux _ _ _ _

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
