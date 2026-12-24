import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMinimum

/-! A finite collection of closed disks suffices when every value also occurs in the interior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable {ι : Type} [Finite ι] {f g : ι → E × ℂ → ℝ} {x : E}

theorem disk_minimum (r : ι → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Equation Z₀ (asComplex (f i)) (x, z) ∧ Equation Z₀ (asComplex (g i)) (x, z) ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i (x, z) - g i (x, z) = f j (x, w) - g j (x, w))
    (i : ι) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (r i)) : 0 ≤ f i (x, z) - g i (x, z) := by
  let p (l : ι) (u : ℂ) := f l (x, u) - g l (x, u)
  let s := ⋃ l : ι, p l '' closedBall (0 : ℂ) (r l)
  have hc : IsCompact s := by
    apply isCompact_iUnion
    intro l
    apply (isCompact_closedBall _ _).image
    exact ((hf l).continuous.comp (continuous_const.prodMk continuous_id)).sub
      ((hg l).continuous.comp (continuous_const.prodMk continuous_id))
  have hm (l : ι) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) (r l)) : p l u ∈ s :=
    Set.mem_iUnion.mpr ⟨l, u, hu, rfl⟩
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn ⟨_, hm i hz⟩ continuous_id.continuousOn
  obtain ⟨k, t, ht, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, w, hw, he⟩ := (h k t ht).2.2
  obtain ⟨h₁, h₂, _⟩ := h j w (ball_subset_closedBall hw)
  refine le_trans ?_ (hmin (hm i hz))
  change 0 ≤ f k (x, t) - g k (x, t)
  rw [he]
  apply fibre_minimum (hf j) (hg j) h₁ h₂
  filter_upwards [isOpen_ball.eventually_mem hw] with v hv
  rw [← he]
  exact hmin (hm j (ball_subset_closedBall hv))

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
