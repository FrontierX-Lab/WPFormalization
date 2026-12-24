import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspJetBounds

/-! A common radius for the singular metric and its smooth correction. -/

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

theorem closed_radii {t : ℝ} (hr : r ≤ t) (hu : Regular a t t u)
    (hd : ∀ y ∈ ball a t, CompleteDisk t (fun w => u (y, w))) :
    Regular a r r u ∧ ∀ y ∈ ball a r, CompleteDisk r (fun w => u (y, w)) := by
  refine ⟨fun y hy w hw => hu y (closedBall_subset_closedBall hr hy) w
    (closedBall_subset_closedBall hr hw), fun y hy => ?_⟩
  obtain ⟨h, h'⟩ := hd y (ball_subset_ball hr hy)
  exact ⟨h, fun z hz => h' z (closedBall_subset_closedBall hr hz)⟩

theorem smooth_iterated {p : E × ℂ} (hu : ContDiffAt ℝ ∞ u p) (bs : List E) :
    ContDiffAt ℝ ∞ (iteratedBase bs u) p := by
  induction bs generalizing u with
  | nil => exact hu
  | cons b bs ih => exact ih (smooth_direction hu (b, 0))

theorem limited_smooth [FiniteDimensional ℝ E]
    (h : ∀ p ∈ closedBall (a, (0 : ℂ)) r, ContDiffAt ℝ ∞ u p) (bs : List E) :
    Limited a r r (iteratedBase bs u) := by
  have hc : ContinuousOn (iteratedBase bs u) (closedBall (a, (0 : ℂ)) r) :=
    fun p hp => (smooth_iterated (h p hp) bs).continuousAt.continuousWithinAt
  obtain ⟨M, hm⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro y hy z hz _
  apply le_trans _ (le_max_left _ _)
  apply hm
  rw [mem_closedBall, Prod.dist_eq]
  exact max_le (mem_ball.mp hy).le (mem_closedBall.mp hz)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
