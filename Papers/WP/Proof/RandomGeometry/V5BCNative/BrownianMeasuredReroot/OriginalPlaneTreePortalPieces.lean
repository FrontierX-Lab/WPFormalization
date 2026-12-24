import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentRegion

/-! Read the three consecutive pieces of an ordered graft in the parent contour. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}

def Piece (C : CyclicLabelledContour V) (a b : ℕ) (x : ℤ) (t : Forest) : Prop :=
  b = a + 2 * t.numNodes ∧ Tracks C a (sites t x) ∧ Reads C a (sites t x)

theorem Piece.ends (h : Piece C a b x t) :
    C.label (C.corner a) = x ∧ C.corner a = C.corner b := by
  have he := (h.2.1 0 (by rw [sites_size]; omega)).1
  rw [Nat.add_zero, sites_first] at he
  exact ⟨he, h.1.symm ▸ h.2.2.endpoints⟩

theorem Piece.bottom (h : Piece C a b x t) {j : ℕ} (hl : a ≤ j) (hr : j ≤ b) :
    floorLabel t x ≤ C.label (C.corner j) := h.2.1.floor hl (h.1 ▸ hr)

theorem Piece.low (h : Piece C a b x t) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ C.label (C.corner j) = floorLabel t x := by
  rw [h.1]
  exact h.2.1.attains

private theorem upper_site (u : Forest) (w : ℤ) (v : Site) (hv : v ∈ sites u w) :
    floorLabel (dual u) (-w) ≤ -v.2 := by
  induction u generalizing w v with
  | nil =>
    rw [sites, List.mem_singleton] at hv
    rw [hv]
    exact le_rfl
  | node i l r hl hr =>
    rw [sites, List.mem_cons, List.mem_append] at hv
    rw [dual, floorLabel, offspring_dual]
    rcases hv with rfl | h | h
    · exact le_trans (min_le_right _ _) (floor_le _ _)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact le_trans (min_le_left _ _) (hl _ u hu)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact le_trans (min_le_right _ _) (hr _ u hu)

theorem Piece.ceiling (h : Piece C a b x t) {j : ℕ} (hl : a ≤ j) (hr : j ≤ b) :
    floorLabel (dual t) (-x) ≤ -C.label (C.corner j) := by
  rw [h.2.1.label hl (by rw [sites_size, ← Nat.add_assoc, ← h.1]; omega)]
  exact upper_site _ _ _ (List.getElem_mem _)

theorem Piece.parts (h : Piece C a b x (graft l i t r)) :
    let p := a + 2 * l.numNodes + 1
    let q := p + 2 * t.numNodes
    Piece C a (p - 1) x l ∧ Piece C p q (offspring x i) t ∧ Piece C (q + 1) b x r := by
  obtain ⟨f, g, _, hg, he, _⟩ := ordered_sites l i t r x
  obtain ⟨hb, ht, hr⟩ := h
  have hc := ht.graft
  have hd := hr.graft
  rw [graft_size] at hb
  rw [he] at ht hr
  have haz := ht.right.unmap hg
  simp only [List.length_append, List.length_map, sites_size] at haz
  refine ⟨⟨rfl, ht.left.left, ?_⟩, ⟨rfl, hc, hd⟩, ⟨by omega, ?_, ?_⟩⟩
  · intro u hu v hv huv
    have h₁ : u < (sites l x ++ (sites t (offspring x i)).map f).length :=
      by rw [List.length_append]; omega
    have h₂ : v < (sites l x ++ (sites t (offspring x i)).map f).length :=
      by rw [List.length_append]; omega
    apply hr u (by rw [List.length_append]; omega) v (by rw [List.length_append]; omega)
    rw [List.getElem_append_left h₁, List.getElem_append_left h₂,
      List.getElem_append_left hu, List.getElem_append_left hv, huv]
  · convert haz using 1
    omega
  · have hh := Reads.center (u := sites l x ++ (sites t (offspring x i)).map f)
      (v := sites r x) (w := []) (f := g) (c := C) (A := a) (by rwa [List.append_nil])
    simp only [List.length_append, List.length_map, sites_size] at hh
    convert hh using 1
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
