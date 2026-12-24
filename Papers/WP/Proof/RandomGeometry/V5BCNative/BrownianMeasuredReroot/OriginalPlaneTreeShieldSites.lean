import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallChain

/-! Address-level decomposition of the three pieces created by a graft.
Only the common root may occur in two pieces. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

def Preserves (f : Site → Site) : Prop := Function.Injective f ∧ ∀ a : Site, (f a).2 = a.2

def Separate (cap : ℤ) (l r : List Site) : Prop := ∀ v ∈ l, v ∈ r → cap < v.2

theorem Separate.map {cap : ℤ} {l r : List Site} (h : Separate cap l r)
    {f : Site → Site} (hf : Preserves f) : Separate cap (l.map f) (r.map f) := by
  intro v hl hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hr
  rw [hf.2]
  exact h u hu ((hf.1 he) ▸ hw)

private theorem extend_separate {cap x : ℤ} (hx : cap < x) {l r : List Site}
    (h : Separate cap l r) (a : List Site) :
    Separate cap (([], x) :: (a.map leftSite ++ l.map rightSite)) (r.map rightSite) := by
  intro v hv hw
  rw [List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | h₁ | h₂
  · exact hx
  · exact (sites_disjoint _ _ h₁ hw).elim
  · exact h.map ⟨rightSite_inj, fun _ => rfl⟩ v h₂ hw

theorem graft_sites (l : Forest) (i : Fin 3) (t r : Forest) {cap x : ℤ} (hx : cap < x) :
    ∃ f g : Site → Site, Preserves f ∧ Preserves g ∧
      sites (graft l i t r) x =
        sites l x ++ (sites t (offspring x i)).map f ++ (sites r x).map g ∧
      Separate cap (sites l x) ((sites t (offspring x i)).map f ++ (sites r x).map g) ∧
      Separate cap ((sites t (offspring x i)).map f) ((sites r x).map g) := by
  induction l with
  | nil =>
    refine ⟨leftSite, rightSite, ⟨leftSite_inj, fun _ => rfl⟩, ⟨rightSite_inj, fun _ => rfl⟩,
      ?_, ?_, ?_⟩
    · simp [graft, sites]
    · intro v hv _
      rw [sites, List.mem_singleton] at hv
      rw [hv]
      exact hx
    · exact fun _ ha hb => (sites_disjoint _ _ ha hb).elim
  | node j u v _ ih =>
    obtain ⟨f, g, hf, hg, he, h₁, h₂⟩ := ih
    refine ⟨rightSite ∘ f, rightSite ∘ g, ⟨rightSite_inj.comp hf.1, hf.2⟩,
      ⟨rightSite_inj.comp hg.1, hg.2⟩, ?_, ?_, ?_⟩
    · rw [graft, sites, sites, he]
      simp only [List.map_append, List.map_map, List.cons_append, List.append_assoc]
    · rw [sites, ← List.map_map, ← List.map_map, ← List.map_append]
      exact extend_separate hx h₁ _
    · rw [← List.map_map, ← List.map_map]
      exact h₂.map ⟨rightSite_inj, fun _ => rfl⟩

theorem sites_size (t : Forest) (x : ℤ) : (sites t x).length = 2 * t.numNodes + 1 := by
  induction t generalizing x with
  | nil => rfl
  | node i l r hl hr =>
    simp only [sites, List.length_cons, List.length_append, List.length_map, hl, hr,
      BinaryTree.numNodes]
    omega

theorem sites_first (t : Forest) (x : ℤ) (h : 0 < (sites t x).length) :
    (sites t x)[0] = ([], x) := by cases t <;> rfl

theorem sites_last (t : Forest) (x : ℤ) :
    (sites t x)[2 * t.numNodes]'(by rw [sites_size]; omega) = ([], x) := by
  have h := sites_size t x
  simp only [sites_eq, List.length_append, List.length_map, List.length_singleton] at h
  simp only [sites_eq]
  rw [List.getElem_append_right (by rw [List.length_map]; omega)]
  simp only [List.length_map, show 2 * t.numNodes - (originalPlaneSpatialContour t x).length = 0
    by omega, List.getElem_cons_zero]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
