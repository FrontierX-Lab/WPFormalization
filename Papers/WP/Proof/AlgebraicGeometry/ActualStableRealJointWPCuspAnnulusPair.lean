import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellBounds

/-! An inner annulus can be opened without touching the support of the first cutoff. -/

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



theorem annulus_pair (n : ℕ) (z : ℂ) :
    annulus (n + 1) =ᶠ[𝓝 z] 0 ∨ annulus (((3 * n + 2 : ℕ) : ℝ) + 1) =ᶠ[𝓝 z] 1 := by
  by_cases hz : z = 0
  · subst z
    exact Or.inl (annulus_zero (by positivity))
  by_cases h : 2 < ‖logSquare z / (n + 1)‖
  · left
    apply (annulus_near _ hz).trans
    exact ((log_square_smooth hz).continuousAt.div_const _).eventually (profile_zero h)
  right
  apply (annulus_near _ hz).trans
  refine ((log_square_smooth hz).continuousAt.div_const _).eventually (profile_one ?_)
  push Not at h
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
    div_le_iff₀ (by positivity)] at h
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((3 * n + 2 : ℕ) : ℝ) + 1),
    div_lt_iff₀ (by positivity)]
  push_cast
  linarith

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
