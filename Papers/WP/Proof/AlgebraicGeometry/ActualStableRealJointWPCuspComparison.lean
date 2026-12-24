import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMinimum

/-! A finite cover including the punctures suffices for the comparison on the whole curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Liouville

open Metric

variable {d : ℕ} {x : Model d} {ι : Type} [Finite ι] {f g : ι → Model d × ℂ → ℝ}

theorem cusp_minimum (r : ι → ℝ)
    (h : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), CuspPair (f i) (g i) (x, z) ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i (x, z) - g i (x, z) = f j (x, w) - g j (x, w))
    (i : ι) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (r i)) : 0 ≤ f i (x, z) - g i (x, z) := by
  let p (l : ι) (u : ℂ) := f l (x, u) - g l (x, u)
  let s := ⋃ l : ι, p l '' closedBall (0 : ℂ) (r l)
  have hc : IsCompact s := by
    apply isCompact_iUnion
    intro l
    apply (isCompact_closedBall _ _).image_of_continuousOn
    exact fun _ hu => (h l _ hu).1.continuous_sub.continuousWithinAt
  have hm (l : ι) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) (r l)) : p l u ∈ s :=
    Set.mem_iUnion.mpr ⟨l, u, hu, rfl⟩
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn ⟨_, hm i hz⟩ continuous_id.continuousOn
  obtain ⟨k, t, ht, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, w, hw, he⟩ := (h k t ht).2
  refine le_trans ?_ (hmin (hm i hz))
  change 0 ≤ f k (x, t) - g k (x, t)
  rw [he]
  apply (h j w (ball_subset_closedBall hw)).1.minimum
  filter_upwards [isOpen_ball.eventually_mem hw] with v hv
  rw [← he]
  exact hmin (hm j (ball_subset_closedBall hv))


theorem cusp_comparison (r : ι → ℝ)
    (h : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), ∀ᶠ p in 𝓝 (x, z), CuspPair (f i) (g i) p ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i p - g i p = f j (p.1, w) - g j (p.1, w)) :
    ∀ᶠ y in 𝓝 x, ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), f i (y, z) = g i (y, z) := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), CuspPair (f i) (g i) (y, z) ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i (y, z) - g i (y, z) = f j (y, w) - g j (y, w) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [ComplexEtale.Forget.Fibre.System.compact_germ
      (isCompact_closedBall _ _) (h i)] with y hy
    exact fun z hz => (hy z hz).self_of_nhds
  filter_upwards [ha] with y hy
  intro i z hz
  refine le_antisymm (sub_nonneg.mp (cusp_minimum r ?_ i hz))
    (sub_nonneg.mp (cusp_minimum r hy i hz))
  intro j w hw
  obtain ⟨hp, l, t, ht, he⟩ := hy j w hw
  refine ⟨hp.flip, l, t, ht, ?_⟩
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg he).trans (neg_sub _ _))

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
