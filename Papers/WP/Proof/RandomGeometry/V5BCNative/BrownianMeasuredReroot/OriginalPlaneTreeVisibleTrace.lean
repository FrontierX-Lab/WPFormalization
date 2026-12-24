import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleWord

/-! Every counted binary leaf produces a distinct visible site in the contour. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

def sites : Forest → ℤ → List Site
  | .nil, z => [([], z)]
  | .node i l r, z => ([], z) ::
      ((sites l (offspring z i)).map leftSite ++ (sites r z).map rightSite)

theorem traces (H R : ℤ) (t : Forest) (z b : ℤ) :
    ∃ S : Finset Site, S.card = visible H R t (z - b) ∧
      ∀ v ∈ S, Trace b (b + R) (sites t z) v := by
  induction t generalizing z with
  | nil =>
    by_cases h : 0 < z - b ∧ z - b < H ∧ z - b ≤ R
    · refine ⟨{([], z)}, by rw [visible, ite_eq_left h, Finset.card_singleton], ?_⟩
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      refine ⟨by simp; omega, [], [], rfl, ?_⟩
      intro v hv _
      simp only [List.nil_append, List.mem_singleton] at hv
      rw [hv]
      exact show b < z by omega
    · exact ⟨∅, by rw [visible, ite_eq_right h, Finset.card_empty], by simp⟩
  | node i l r hl hr =>
    by_cases h : 0 < z - b ∧ z - b < H
    · obtain ⟨L, hL, hp⟩ := hl (offspring z i)
      obtain ⟨T, hT, hq⟩ := hr z
      have hd : Disjoint (L.image leftSite) (T.image rightSite) := by
        rw [Finset.disjoint_left]
        intro v hv hw
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨w, _, he⟩ := Finset.mem_image.mp hw
        exact separate u w he.symm
      refine ⟨L.image leftSite ∪ T.image rightSite, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ leftSite_inj,
          Finset.card_image_of_injective _ rightSite_inj, hL, hT, visible, ite_eq_left h]
        rw [show offspring (z - b) i = offspring z i - b by unfold offspring; omega]
      · intro v hv
        rw [sites]
        refine Trace.cons ?_ (show b < z by omega)
        rcases Finset.mem_union.mp hv with hv | hv
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          exact ((hp _ hu).map leftSite_inj (fun _ => rfl)).left (sites_disjoint _ _)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          exact ((hq _ hu).map rightSite_inj (fun _ => rfl)).right (sites_disjoint _ _)
    · exact ⟨∅, by rw [visible, ite_eq_right h, Finset.card_empty], by simp⟩

def readSite (e : SpatialPlaneContourVisit) : Site := (e.visit.source, e.sourceLabel)

theorem sites_eq (t : Forest) (z : ℤ) :
    sites t z = (originalPlaneSpatialContour t z).map readSite ++ [([], z)] := by
  induction t generalizing z with
  | nil => rfl
  | node i l r hl hr =>
    have he : readSite ∘ SpatialPlaneContourVisit.mapAddress (0 :: ·) =
        leftSite ∘ readSite := rfl
    have he' : readSite ∘ SpatialPlaneContourVisit.mapAddress nextSiblingAddress =
        rightSite ∘ readSite := rfl
    rw [sites, hl, hr, originalPlaneSpatialContour]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, he, he',
      List.append_assoc, List.cons_append, List.nil_append]
    rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
