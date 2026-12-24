import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterMiss
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontGate

/-! A graft isolates all child addresses. Only the root address occurs in both side forests. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

private theorem middle_disjoint {l m : List Site} (h : List.Disjoint m l)
    (u : List Site) (x : ℤ) (h₀ : ([], x) ∉ m) :
    List.Disjoint (m.map rightSite) (([], x) :: (u.map leftSite ++ l.map rightSite)) := by
  intro v hv hw
  rw [List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hw | hw
  · obtain ⟨w, h₁, h₂⟩ := List.mem_map.mp hv
    exact h₀ (rightSite_inj (show rightSite w = rightSite ([], x) from h₂) ▸ h₁)
  · exact sites_disjoint _ _ hw hv
  · obtain ⟨w, h₁, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, h₂, he⟩ := List.mem_map.mp hw
    exact h h₁ (rightSite_inj he ▸ h₂)

private theorem outer_share {l r : List Site} {x : ℤ}
    (h : ∀ a ∈ l, a ∈ r → a = ([], x)) (u : List Site) :
    ∀ a ∈ ([], x) :: (u.map leftSite ++ l.map rightSite),
      a ∈ r.map rightSite → a = ([], x) := by
  intro v hv hw
  rw [List.mem_cons, List.mem_append] at hv
  rcases hv with he | hv | hv
  · exact he
  · exact (sites_disjoint _ _ hv hw).elim
  · obtain ⟨w, h₁, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, h₂, he⟩ := List.mem_map.mp hw
    rw [h w h₁ (rightSite_inj he ▸ h₂)]
    rfl

theorem ordered_sites (l : Forest) (i : Fin 3) (t r : Forest) (x : ℤ) :
    ∃ f g : Site → Site, Preserves f ∧ Preserves g ∧
      sites (graft l i t r) x =
        sites l x ++ (sites t (offspring x i)).map f ++ (sites r x).map g ∧
      List.Disjoint ((sites t (offspring x i)).map f) (sites l x) ∧
      List.Disjoint ((sites t (offspring x i)).map f) ((sites r x).map g) ∧
      ∀ a ∈ sites l x, a ∈ (sites r x).map g → a = ([], x) := by
  induction l with
  | nil =>
    refine ⟨leftSite, rightSite, ⟨leftSite_inj, fun _ => rfl⟩, ⟨rightSite_inj, fun _ => rfl⟩,
      ?_, ?_, sites_disjoint _ _, ?_⟩
    · simp [graft, sites]
    · intro v hv hw
      rw [sites, List.mem_singleton] at hw
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact List.cons_ne_nil _ _ (congrArg Prod.fst hw)
    · intro v hv _
      exact List.mem_singleton.mp hv
  | node j u v _ ih =>
    obtain ⟨f, g, hf, hg, he, h₁, h₂, h₃⟩ := ih
    refine ⟨rightSite ∘ f, rightSite ∘ g, ⟨rightSite_inj.comp hf.1, hf.2⟩,
      ⟨rightSite_inj.comp hg.1, hg.2⟩, ?_, ?_, ?_, ?_⟩
    · rw [graft, sites, sites, he]
      simp only [List.map_append, List.map_map, List.cons_append, List.append_assoc]
    · rw [sites, ← List.map_map]
      exact middle_disjoint h₁ _ _ (fun h => h₁ h
        (by rw [← sites_first v x (by rw [sites_size]; omega)]; exact List.getElem_mem _))
    · rw [← List.map_map, ← List.map_map]
      intro b hb hc
      obtain ⟨w, h, rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, h', h''⟩ := List.mem_map.mp hc
      exact h₂ h (rightSite_inj h'' ▸ h')
    · rw [sites, ← List.map_map]
      exact outer_share h₃ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
