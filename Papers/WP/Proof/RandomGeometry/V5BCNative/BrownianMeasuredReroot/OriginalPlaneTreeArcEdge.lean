import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcRepeat
import Batteries.Tactic.OpenPrivate

/-! Each successor descends along a single cyclic interval on which
the endpoint label is a lower bound. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private periodic_corner from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeVisit

variable {V : Type} {c : CyclicLabelledContour V} {v w : V}

theorem corner_index (c : CyclicLabelledContour V) (v : V) : ∃ i < c.size, c.corner i = v := by
  obtain ⟨i, rfl⟩ := c.visits v
  exact ⟨i % c.size, Nat.mod_lt _ c.size_pos,
    by rw [← periodic_corner c _ (i / c.size), Nat.mod_add_div]⟩

theorem linked_edge (h : c.Down (some v) (some w)) :
    ∃ i j, i ≤ c.size ∧ j ≤ c.size ∧ c.corner i = v ∧ c.corner j = w ∧
      linked c (c.label w) i j := by
  obtain ⟨a, b, ha, hb, hab, hz, hh⟩ := h
  let L := c.size * (a / c.size)
  let i := a % c.size
  let j := b - L
  have hi : i < c.size := Nat.mod_lt a c.size_pos
  have he : i + L = a := Nat.mod_add_div _ _
  have hp (k : ℕ) : c.corner (k + L) = c.corner k := periodic_corner c k _
  have hv : c.corner i = v := by rw [← hp i, he, ha]
  have hw : c.corner j = w := by rw [← hp j, show j + L = b by omega, hb]
  have hm (k : ℕ) (hk : i < k) (hk' : k < j) : c.label v ≤ c.label (c.corner k) := by
    rw [← hp k]
    exact hh _ (by omega) (by omega)
  have hl (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j) : c.label w ≤ c.label (c.corner k) := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [hv]; omega
    rcases hk'.eq_or_lt with rfl | hk'
    · exact (congrArg c.label hw).ge
    exact (show c.label w ≤ c.label v by omega).trans (hm k hk hk')
  rcases le_or_gt j c.size with hj | hj
  · exact ⟨i, j, hi.le, hj, hv, hw, linked_direct (by omega) hl⟩
  have hj' : j - c.size ≤ i := by
    by_contra! hh'
    have ht := hm _ hh' (by omega)
    rw [← c.periodic (j - c.size), Nat.sub_add_cancel hj.le, hw] at ht
    omega
  have hw' : c.corner (j - c.size) = w := by
    rw [← c.periodic _, Nat.sub_add_cancel hj.le, hw]
  refine ⟨i, j - c.size, hi.le, hj'.trans hi.le, hv, hw', (linked_wrap _ _ ?_).symm⟩
  intro k hk hk'
  rcases hk' with h₁ | h₁
  · rw [← c.periodic k]
    exact hl _ (by omega) (by omega)
  exact hl k h₁ (hk.trans hj.le)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
