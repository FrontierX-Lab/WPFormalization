import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldSequence

/-! A contour outside the plateau has no low labels. Its low corners all
belong to one interval that contains the ordered protected cuts. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {A E a b K R : ℕ}
variable {D x : ℤ} {ps : List ℤ} {t : Forest}

theorem Tracks.floor {u : ℕ} (h : Tracks c A (sites t x))
    (hu : A ≤ u) (hu' : u ≤ A + 2 * t.numNodes) : floorLabel t x ≤ c.label (c.corner u) := by
  rw [h.label hu (by rw [sites_size]; omega)]
  exact floor_site _ _ _ (List.getElem_mem _)

theorem Tracks.inside {l r : Forest} {i : Fin 3} {u : ℕ}
    (h : Tracks c A (sites (Width.graft l i t r) x)) (hl : safe K R x l) (hr : safe K R x r)
    (hu : A ≤ u) (hu' : u ≤ A + 2 * (Width.graft l i t r).numNodes)
    (hx : c.label (c.corner u) ≤ -((K : ℤ) * R)) :
    A + 2 * l.numNodes + 1 ≤ u ∧ u ≤ A + 2 * l.numNodes + 1 + 2 * t.numNodes := by
  obtain ⟨f, g, _, hg, he, _, _⟩ := graft_sites l i t r (show x - 1 < x by omega)
  rw [he] at h
  rw [graft_size] at hu'
  have hz := h.right.unmap hg
  simp only [List.length_append, List.length_map, sites_size] at hz
  constructor
  · by_contra! hn
    exact (lt_of_lt_of_le hl (h.left.left.floor hu (by omega))).not_ge hx
  · by_contra! hn
    exact (lt_of_lt_of_le hr (hz.floor (by omega) (by omega))).not_ge hx

theorem Ascent.tracked (h : Ascent K R D ps x t) (ht : Tracks c A (sites t x)) :
    ∃ (a : ℕ) (u : Forest), A ≤ a ∧ a + 2 * u.numNodes ≤ A + 2 * t.numNodes ∧
      Chain K R D ps (4 * band K R) u ∧ Tracks c a (sites u (4 * band K R)) ∧
      ∀ j, A ≤ j → j ≤ A + 2 * t.numNodes → c.label (c.corner j) ≤ -((K : ℤ) * R) →
        a ≤ j ∧ j ≤ a + 2 * u.numNodes := by
  induction h generalizing A with
  | base h => exact ⟨A, _, le_rfl, le_rfl, h, ht, fun _ h₁ h₂ _ => ⟨h₁, h₂⟩⟩
  | step _ hl hr _ ih =>
    obtain ⟨a, u, ha, hu, h₁, h₂, hj⟩ := ih ht.graft
    refine ⟨a, u, by omega, by rw [graft_size]; omega, h₁, h₂, ?_⟩
    intro j hleft hright hlow
    have hh := ht.inside hl hr hleft hright hlow
    exact hj j hh.1 hh.2 hlow

theorem ascent_shields {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
    (h : Ascent K R D ps 0 (originalPlaneSpatialTree q))
    (hp : ∀ p ∈ ps, legal K R p) :
    let C := (originalPlaneLabelledTreeContour hm q).contour
    ∃ (a b : ℕ) (l r : ℕ → ℕ), a ≤ b ∧ b ≤ 2 * m ∧
      (∀ i ≤ 2 * m, C.label (C.corner i) ≤ -((K : ℤ) * R) → a ≤ i ∧ i ≤ b) ∧
      (∀ i (hi : i < ps.length), a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧
        Shield C (2 * m) a b (l i) (r i) (ps[i] - 2 * R) ps[i] R ∧
        ∃ j, l i ≤ j ∧ j ≤ r i ∧ C.label (C.corner j) < ps[i] - 2 * R) ∧
      (∀ i j, i < j → j < ps.length → r j ≤ l i) := by
  obtain ⟨a, u, _, hb, hs, ht, hi⟩ := h.tracked (tracks_contour hm q)
  rw [original_size, Nat.zero_add] at hb hi
  obtain ⟨l, r, h₀, h₁⟩ := chain_shields hs hp hb ht
  exact ⟨a, _, l, r, Nat.le_add_right a _, hb, fun i => hi i (Nat.zero_le i), h₀, h₁⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
