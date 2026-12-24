import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitRank

/-! Visibility in the linearized contour ending at the closing copy of the root.
The two lists of addresses after a binary split have disjoint images. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

abbrev Site := PlaneAddress × ℤ

def relabel (f : PlaneAddress → PlaneAddress) (v : Site) : Site := (f v.1, v.2)

def leftSite : Site → Site := relabel (0 :: ·)

def rightSite : Site → Site := relabel nextSiblingAddress

theorem leftSite_inj : Function.Injective leftSite := by
  rintro ⟨a, z⟩ ⟨b, w⟩ h
  simpa [leftSite, relabel] using h

theorem rightSite_inj : Function.Injective rightSite := by
  rintro ⟨a, z⟩ ⟨b, w⟩ h
  obtain ⟨ha, hw⟩ := Prod.mk.inj h
  exact Prod.ext (nextSiblingAddress_injective ha) hw

theorem separate (a b : Site) : leftSite a ≠ rightSite b := by
  rcases b with ⟨_ | ⟨b, t⟩, w⟩ <;> simp [leftSite, rightSite, relabel, nextSiblingAddress]

def Trace (H top : ℤ) (l : List Site) (a : Site) : Prop :=
  a.2 ≤ top ∧ ∃ u v : List Site, l = u ++ a :: v ∧
    ∀ b ∈ u ++ [a], b ∈ a :: v → H < b.2

variable {H top : ℤ} {l r : List Site} {a b : Site}

theorem Trace.mem (h : Trace H top l a) : a ∈ l := by
  obtain ⟨_, u, v, rfl, _⟩ := h
  simp

theorem Trace.map (h : Trace H top l a) {f : Site → Site} (hf : Function.Injective f)
    (hp : ∀ v, (f v).2 = v.2) : Trace H top (l.map f) (f a) := by
  obtain ⟨ha, u, v, rfl, ht⟩ := h
  refine ⟨(hp a).trans_le ha, u.map f, v.map f, by simp, ?_⟩
  intro b hu hv
  rw [← List.map_singleton, ← List.map_append] at hu
  rw [← List.map_cons] at hv
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hu
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hv
  rw [hp]
  exact ht _ hb' ((hf he) ▸ hc)

theorem Trace.cons (h : Trace H top l a) (hb : H < b.2) : Trace H top (b :: l) a := by
  obtain ⟨ha, u, v, rfl, ht⟩ := h
  refine ⟨ha, b :: u, v, rfl, ?_⟩
  intro c hu hv
  rw [List.cons_append, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact hb
  · exact ht _ hu hv

theorem Trace.left (h : Trace H top l a) (hd : List.Disjoint l r) : Trace H top (l ++ r) a := by
  obtain ⟨ha, u, v, rfl, ht⟩ := h
  refine ⟨ha, u, v ++ r, by simp, ?_⟩
  intro b hu hv
  rw [← List.cons_append, List.mem_append] at hv
  rcases hv with hv | hv
  · exact ht _ hu hv
  · exact (hd (by simp only [List.mem_append, List.mem_cons] at hu ⊢
                  tauto) hv).elim

theorem Trace.right (h : Trace H top r a) (hd : List.Disjoint l r) : Trace H top (l ++ r) a := by
  obtain ⟨ha, u, v, rfl, ht⟩ := h
  refine ⟨ha, l ++ u, v, by simp, ?_⟩
  intro b hu hv
  rw [List.append_assoc, List.mem_append] at hu
  rcases hu with hu | hu
  · exact (hd hu (List.mem_append_right _ hv)).elim
  · exact ht _ hu hv

theorem sites_disjoint (l r : List Site) : List.Disjoint (l.map leftSite) (r.map rightSite) := by
  intro b hb hc
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨v, _, he⟩ := List.mem_map.mp hc
  exact separate u v he.symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
