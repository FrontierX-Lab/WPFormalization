import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnDown

/-! At any starting corner, and after any sufficiently long descent,
the two copies of a reached vertex can only enclose a deep level if
the tree contains a rotated occurrence of the distinguished branch. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility
variable {V : Type} {d z : ℤ} {m : ℕ}

def largeRepeat (c : CyclicLabelledContour V) (d z : ℤ) : Prop :=
  ∃ A < c.size, ∃ (N : ℕ) (v : V) (γ : ℕ → Option V),
    3 * d ≤ N ∧ γ 0 = some (c.corner A) ∧ γ N = some v ∧
    (∀ k < N, c.Down (γ k) (γ (k + 1))) ∧
    ∃ i k j, i ≤ k ∧ k ≤ j ∧ j ≤ c.size ∧ c.corner (A + i) = v ∧ c.corner (A + j) = v ∧
      c.label (c.corner (A + k)) ≤ c.label v - z

theorem repeat_fork {c : CyclicLabelledContour V} {u : Forest}
    (hd : 0 < d) (he : 2 * u.numNodes = c.size)
    (ht : ∀ x, Tracks (shifted c x) 0 (sites u x)) (h : largeRepeat c d z) :
    someTurn (forkEvent d z) (2 * c.size) u := by
  obtain ⟨A, ha, N, v, γ, hn, h₀, hv, hg, i, k, j, hi, hj, hj', hi', hv', hl⟩ := h
  let r := shifted c (-c.label v)
  let s := rolled r A ha.le
  have h₁ : Forward s N v := by
    apply forward_down γ _ _ hv
    · simpa only [s, rolled, Nat.add_zero, r, shifted] using h₀
    exact fun a h => down_rolled ha.le _ (hg a h)
  have h₂ : s.label v = 0 := add_neg_cancel _
  have h₃ : s.label (s.corner 0) = (N : ℤ) := by have := h₁.level; omega
  have h₄ : Tracks s 0 (sites (turnRoot^[A] u) (s.label (s.corner 0))) := by
    have hr : Tracks r A (sites (turnRoot^[A] u) (r.label (r.corner A))) :=
      (ht _).turns he A
    simpa only [s, rolled, Tracks, Nat.zero_add, Nat.add_zero] using hr
  have h₅ : 2 * (turnRoot^[A] u).numNodes = s.size := by rw [turns_size]; exact he
  have h₆ : s.label (s.corner k) ≤ -z := by
    change c.label (c.corner (A + k)) + -c.label v ≤ -z
    omega
  obtain ⟨q, hq⟩ := h₁.repeated h₂ h₄ h₅ (i := i) (j := j) hi' hv' hi hj hj' h₆
  have h₇ := hq.someTurn hd (h₃.symm ▸ hn)
  exact h₇.prepend (by rw [turns_size, he]; omega)

theorem original_repeat_fork (hd : 0 < d) (hm : 0 < m) (q : PlaneLabelledTree m)
    (h : largeRepeat (originalPlaneLabelledTreeContour hm q).contour d z) :
    someTurn (forkEvent d z) (4 * m) (originalPlaneSpatialTree q) := by
  have he : 2 * (originalPlaneSpatialTree q).numNodes =
      (originalPlaneLabelledTreeContour hm q).contour.size := by
    rw [original_size]
    exact (originalPlaneSpatialContour_duration q).symm
  have hv := repeat_fork hd he (shifted_tracks hm q) h
  rwa [← he, original_size, show 2 * (2 * m) = 4 * m by omega] at hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
