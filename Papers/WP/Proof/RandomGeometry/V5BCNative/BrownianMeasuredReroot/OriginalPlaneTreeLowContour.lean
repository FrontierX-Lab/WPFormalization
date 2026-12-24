import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath

/-! Low vertices and low contour slots of the original ordered tree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private def readLow (y : ℤ) (v : SpatialPlaneContourVisit) : ℕ :=
  if v.sourceLabel ≤ y then 1 else 0

private theorem low_contour (t : Forest) (x y : ℤ) :
    ((originalPlaneSpatialContour t x).map (readLow y)).sum +
      2 * (if x ≤ y + 1 then 1 else 0) ≤ 2 * low t x (y + 1) := by
  induction t generalizing x with
  | nil => simp [originalPlaneSpatialContour, low]
  | node m l r hl hr =>
    let a := offspring x m
    have h (f : PlaneAddress → PlaneAddress) :
        readLow y ∘ SpatialPlaneContourVisit.mapAddress f = readLow y := rfl
    specialize hl a
    specialize hr x
    rw [low, originalPlaneSpatialContour]
    simp only [List.map_append, List.map_map, h, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    change ((if x ≤ y then 1 else 0) +
      ((originalPlaneSpatialContour l a).map (readLow y)).sum +
      (if a ≤ y then 1 else 0) +
      ((originalPlaneSpatialContour r x).map (readLow y)).sum) + _ ≤ _
    have h₁ : a ≤ x + 1 := by unfold a offspring; omega
    change _ ≤ 2 * (low l a (y + 1) + low r x (y + 1))
    split_ifs at * <;> omega

private theorem low_floor (t : Forest) (x b : ℤ) (h : b ≤ x)
    (hg : ∀ v ∈ originalPlaneSpatialContour t x, b ≤ v.sourceLabel) :
    b ≤ floorLabel t x := by
  induction t generalizing x with
  | nil => exact h
  | node m l r hl hr =>
    simp only [originalPlaneSpatialContour, List.mem_append, List.mem_singleton, List.mem_map] at hg
    rw [floorLabel]
    refine le_min (hl (offspring x m) ?_ ?_) (hr x h ?_)
    · exact hg _ (Or.inl (Or.inr rfl))
    · intro v hv
      exact hg (v.mapAddress (0 :: ·)) (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩)))
    · intro v hv
      exact hg (v.mapAddress nextSiblingAddress) (Or.inr ⟨v, hv, rfl⟩)

variable {n : ℕ} (hn : 0 < n) (q : PlaneLabelledTree n)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hn q
local notation "W" => originalPlaneSpatialContour (T) 0

theorem minimum_le_floor : (C).contour.minimum ≤ floorLabel (T) 0 := by
  apply low_floor
  · have h := (C).contour.minimum_le ((C).vertex ⟨0, (C).size_pos⟩)
    rw [show (C).contour.label ((C).vertex ⟨0, (C).size_pos⟩) = 0 from
      planeSpatialContour_first_sourceLabel_zero _ _] at h
    exact h
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  exact (C).contour.minimum_le ((C).vertex i)

theorem slots_le_low (y : ℤ) :
    (∑ i : Fin (W).length, if (C).contour.label ((C).vertex i) ≤ y then 1 else 0) ≤
      2 * low (T) 0 (y + 1) := by
  have h := low_contour (T) 0 y
  have he : ((W).map (readLow y)).sum =
      ∑ i : Fin (W).length, readLow y ((W).get i) := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [he] at h
  exact (Nat.le_add_right _ _).trans h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
