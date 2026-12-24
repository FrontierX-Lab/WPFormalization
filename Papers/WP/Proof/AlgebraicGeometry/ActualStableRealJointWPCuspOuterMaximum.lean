import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMinimum

/-! Transfer a maximum away from the puncture to the outer circle. -/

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

theorem outer_max {B : ℝ}
    (hc : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ContinuousAt f z)
    (ho : ∀ z ∈ sphere (0 : ℂ) r, f z ≤ B)
    (hi : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → IsLocalMax f z → f z ≤ B)
    (hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≤ B)
    (hx : x ∈ closedBall (0 : ℂ) r) (hn : x ≠ 0) : f x ≤ B := by
  by_contra! h
  obtain ⟨ε, hp, hd'⟩ := Metric.mem_nhdsWithin_iff.mp hz
  let K := closedBall (0 : ℂ) r \ ball (0 : ℂ) (ε / 2)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have h₀ (z : ℂ) (hm : z ∈ K) : z ≠ 0 :=
    fun e => hm.2 (e.symm ▸ mem_ball_self (half_pos hp))
  have ht : ContinuousOn f K :=
    fun z hm => (hc _ hm.1 (h₀ _ hm)).continuousWithinAt
  have hx' : x ∈ K := ⟨hx, fun h' => h.not_ge (hd' ⟨
    (ball_subset_ball (half_le_self hp.le) h'), hn⟩)⟩
  obtain ⟨y, hy, hy'⟩ := hk.exists_isMaxOn ⟨x, hx'⟩ ht
  have hB := h.trans_le (hy' hx')
  have hl : ε / 2 < dist y 0 := by
    by_contra! hl
    exact hB.not_ge (hd' ⟨ (mem_ball.mpr (hl.trans_lt (half_lt_self hp))), h₀ _ hy⟩)
  have hu : y ∈ ball (0 : ℂ) r :=
    mem_ball.mpr ((mem_closedBall.mp hy.1).lt_of_ne fun e => hB.not_ge (ho y e))
  have hs : K ∈ 𝓝 y :=
    inter_mem
      (mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall) (mem_of_superset
      (continuousAt_id.dist continuousAt_const |>.eventually (lt_mem_nhds hl))
      fun a hh hm => (show ε / 2 < dist a 0 from hh).not_ge (mem_ball.mp hm).le)
  exact hB.not_ge (hi y hu (h₀ _ hy) (Eventually.mono hs fun _ hh => hy' hh))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
