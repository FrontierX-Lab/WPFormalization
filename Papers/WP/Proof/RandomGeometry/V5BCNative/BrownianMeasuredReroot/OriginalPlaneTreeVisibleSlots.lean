import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowCrossing

/-! Transfer visibility to actual cyclic corner ranks. The site at index
2m is the root, with both the same address and the same label as at index 0. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

theorem Trace.ranks {l : List Site} {H top : ℤ} {v : Site} (hv : Trace H top l v)
    (f : ℕ → Site) (hf : ∀ i (hi : i < l.length), f i = l[i]) :
    ∃ k, k < l.length ∧ f k = v ∧
      ∀ i j, i ≤ k → k ≤ j → j < l.length → f i = f j → H < (f i).2 := by
  obtain ⟨_, u, w, rfl, ht⟩ := hv
  have hl : (u ++ v :: w).length = u.length + (w.length + 1) := by simp
  have hk : u.length < (u ++ v :: w).length := by omega
  have he : f u.length = v := by
    rw [hf _ hk, List.getElem_append_right le_rfl]
    simp
  refine ⟨u.length, hk, he, ?_⟩
  intro i j hi hj hj' h
  apply ht
  · rcases eq_or_lt_of_le hi with h' | h'
    · simp [h', he]
    · rw [hf _ (hi.trans_lt hk), List.getElem_append_left h']
      exact List.mem_append_left _ (List.getElem_mem _)
  · rw [h, hf _ hj', List.getElem_append_right hj]
    exact List.getElem_mem _

private theorem first_site (t : Forest) (h : 0 < (originalPlaneSpatialContour t 0).length) :
    readSite ((originalPlaneSpatialContour t 0).get ⟨0, h⟩) = ([], 0) := by
  cases t with
  | nil => simp [originalPlaneSpatialContour] at h
  | node i l r => rfl

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "W" => originalPlaneSpatialContour (T) 0

theorem sites_length (q : PlaneLabelledTree m) :
    (sites (originalPlaneSpatialTree q) 0).length = 2 * m + 1 := by
  simp [sites_eq, originalPlaneSpatialContour_duration]

theorem corner_site (i : ℕ) (hi : i < (sites (T) 0).length) :
    ((L).corner i).val = (sites (T) 0)[i] := by
  simp only [sites_eq] at hi ⊢
  have hi' : i ≤ (W).length := by simpa using hi
  rcases lt_or_eq_of_le hi' with h | h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
    let j : Fin (W).length := ⟨i, h⟩
    rw [show (L).corner i = (C).vertex j from (C).contour_corner_fin j]
    rfl
  · subst i
    rw [List.getElem_append_right (by simp)]
    have he : (C).wrap (W).length = ⟨0, (C).size_pos⟩ := Fin.ext (Nat.mod_self _)
    rw [FiniteLabelledContour.contour_corner, he]
    simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
    exact first_site (T) (C).size_pos

theorem trace_visible {H top : ℤ} {v : Site} (hv : Trace H top (sites (T) 0) v) :
    ∃ u ∈ VisibleSet (L) (2 * m) 0 (2 * m) H top, u.val = v := by
  obtain ⟨k, hk, he, hc⟩ := hv.ranks (fun i => ((L).corner i).val) (corner_site hm q)
  rw [sites_length] at hk hc
  refine ⟨(L).corner k, ⟨?_, k, Nat.zero_le _, by omega, rfl, ?_⟩, he⟩
  · exact (congrArg Prod.snd he).trans_le hv.1
  · intro i j hi hj hj' h
    exact hc _ _ hi hj (by omega) (congrArg Subtype.val h)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
