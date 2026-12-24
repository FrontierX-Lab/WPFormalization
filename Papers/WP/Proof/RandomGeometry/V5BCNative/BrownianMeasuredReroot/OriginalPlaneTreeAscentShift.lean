import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentLocate

/-! The shifted contour uses zero for the target of the first descent.
Its corner vertices and all successor edges are unchanged. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {m K : ℕ} {B : ℤ}

def shifted (c : CyclicLabelledContour V) (x : ℤ) : CyclicLabelledContour V where
  size := c.size
  size_pos := c.size_pos
  corner := c.corner
  periodic := c.periodic
  visits := c.visits
  label v := c.label v + x
  label_step i := by have := c.label_step i; omega
  minimum := c.minimum + x
  minimum_le v := by have := c.minimum_le v; omega
  minimum_attained := by
    obtain ⟨v, hv⟩ := c.minimum_attained
    exact ⟨v, congrArg (· + x) hv⟩

theorem shift_edge (c : CyclicLabelledContour V) (x : ℤ) (a b : ℕ) :
    (shifted c x).IsSuccessorCorner a b ↔ c.IsSuccessorCorner a b := by
  simp only [CyclicLabelledContour.IsSuccessorCorner, shifted, add_le_add_iff_right]
  have he : c.label (c.corner b) + x + 1 = c.label (c.corner a) + x ↔
      c.label (c.corner b) + 1 = c.label (c.corner a) := by omega
  rw [he]

theorem shifted_tracks (hm : 0 < m) (q : PlaneLabelledTree m) (x : ℤ) :
    Tracks (shifted (originalPlaneLabelledTreeContour hm q).contour x) 0
      (sites (originalPlaneSpatialTree q) x) := by
  have ht : sites (originalPlaneSpatialTree q) x =
      (sites (originalPlaneSpatialTree q) 0).map (addHeight x) := by
    simpa only [zero_add] using sites_add (originalPlaneSpatialTree q) 0 x
  rw [ht]
  intro i hi
  have h := tracks_contour hm q i (by simpa only [List.length_map] using hi)
  rw [List.getElem_map]
  refine ⟨congrArg (· + x) h.1, ?_⟩
  intro j hj he
  rw [List.getElem_map]
  exact congrArg _ (h.2 j (by simpa only [List.length_map] using hj) he)

theorem minimum_no_place (hm : 0 < m) (q : PlaneLabelledTree m) (x : ℤ) {k : ℕ}
    (hB : 0 < B) (hf : (originalPlaneLabelledTreeContour hm q).contour.minimum + x ≤ 0)
    (hn : ∀ i < k, ¬Placement (shifted (originalPlaneLabelledTreeContour hm q).contour x)
      (2 * m) K (layer B i)) :
    stopped (failure K) B k x (originalPlaneSpatialTree q) := by
  apply (shifted_tracks hm q x).no_place (by rw [original_size]) hB _ hn
  have ht := floor_shift (originalPlaneSpatialTree q) 0 x
  rw [zero_add] at ht
  rw [ht]
  exact le_trans (add_le_add_left (floor_le_minimum hm q) _) hf

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
