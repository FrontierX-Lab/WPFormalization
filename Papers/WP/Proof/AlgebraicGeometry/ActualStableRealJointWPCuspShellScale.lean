import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusLap

/-! Logarithmic scales bound the cost of radial cutoffs. -/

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

def cost (z : ℂ) := 1 + (radialScale z)⁻¹

theorem cost_ge (z : ℂ) : 1 ≤ cost z :=
  le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg _))

theorem shell_scale {a : ℝ} (ha : 0 < a) (hz : z ≠ 0)
    (lo : 1 ≤ ‖logSquare z / a‖) (hi : ‖logSquare z / a‖ ≤ 2)
    {b : ℂ} (hb : ‖b‖ = 1) :
    (dir b logSquare z / a) ^ 2 ≤ 4 * (radialScale z)⁻¹ := by
  rw [log_square, norm_div, norm_mul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at lo hi
  have hs := (div_le_iff₀ ha).mp hi
  have hk := (le_div_iff₀ ha).mp lo
  have ht : 0 < ‖Real.log ‖z‖‖ := by linarith
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖dir b logSquare z / a‖ ≤ 2 / (‖z‖ * ‖Real.log ‖z‖‖) := by
    rw [norm_div, Real.norm_of_nonneg ha.le, ← div_div]
    exact (div_le_div_of_nonneg_right (log_square_bound hz hb) ha.le).trans
      (div_le_div_of_nonneg_left (by positivity) ht (by linarith))
  have h := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Real.norm_eq_abs, sq_abs, div_pow 2, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [radialScale, mul_pow, ← div_eq_mul_inv]
  norm_num at h
  exact h

theorem annulus_eventually (hz : z ≠ 0) :
    ∀ᶠ j : ℕ in atTop, annulus (j + 1) =ᶠ[𝓝 z] 1 := by
  obtain ⟨N, hn⟩ := exists_nat_gt ‖logSquare z‖
  filter_upwards [eventually_ge_atTop N] with j hj
  have h : ‖logSquare z / (j + 1)‖ < 1 := by
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1),
      div_lt_iff₀ (by positivity)]
    linarith [show (N : ℝ) ≤ j by exact_mod_cast hj]
  apply (annulus_near _ hz).trans
  exact ((log_square_smooth hz).continuousAt.div_const _).eventually (profile_one h)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
