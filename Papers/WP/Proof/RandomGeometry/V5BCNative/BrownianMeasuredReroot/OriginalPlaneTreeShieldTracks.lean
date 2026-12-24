import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldSites

/-! A linear interval of a larger contour reads the labels and distinguishes
the different sites in a smaller ordered tree. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {A : ℕ} {l r : List Site}

def Tracks (c : CyclicLabelledContour V) (A : ℕ) (l : List Site) : Prop :=
  ∀ i (hi : i < l.length), c.label (c.corner (A + i)) = l[i].2 ∧
    ∀ j (hj : j < l.length), c.corner (A + i) = c.corner (A + j) → l[i] = l[j]

theorem Tracks.left (h : Tracks c A (l ++ r)) : Tracks c A l := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := h i (by rw [List.length_append]; omega)
  simp only [List.getElem_append_left hi] at h₁ h₂
  refine ⟨h₁, ?_⟩
  intro j hj he
  have hv := h₂ j (by rw [List.length_append]; omega) he
  rw [List.getElem_append_left hj] at hv
  exact hv

theorem Tracks.right (h : Tracks c A (l ++ r)) : Tracks c (A + l.length) r := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := h (l.length + i) (by rw [List.length_append]; omega)
  have hh : l.length ≤ l.length + i := by omega
  simp only [← Nat.add_assoc, List.getElem_append_right hh, Nat.add_sub_cancel_left] at h₁ h₂
  refine ⟨h₁, ?_⟩
  intro j hj he
  have hv := h₂ (l.length + j) (by rw [List.length_append]; omega)
    (by rwa [← Nat.add_assoc])
  simpa only [List.getElem_append_right (Nat.le_add_right l.length j), Nat.add_sub_cancel_left]
    using hv

theorem Tracks.unmap {f : Site → Site} (h : Tracks c A (l.map f)) (hf : Preserves f) :
    Tracks c A l := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := h i (by simpa using hi)
  refine ⟨by simpa only [List.getElem_map, hf.2] using h₁, ?_⟩
  intro j hj he
  have hv := h₂ j (by simpa using hj) he
  rw [List.getElem_map, List.getElem_map] at hv
  exact hf.1 hv

theorem Tracks.label (h : Tracks c A l) {u : ℕ} (hu : A ≤ u) (hu' : u < A + l.length) :
    c.label (c.corner u) = (l[u - A]'(by omega)).2 := by
  have hv := (h (u - A) (by omega)).1
  rwa [Nat.add_sub_of_le hu] at hv

theorem Tracks.eq (h : Tracks c A l) {u v : ℕ} (hu : A ≤ u) (hu' : u < A + l.length)
    (hv : A ≤ v) (hv' : v < A + l.length) (he : c.corner u = c.corner v) :
    l[u - A]'(by omega) = l[v - A]'(by omega) := by
  exact (h (u - A) (by omega)).2 (v - A) (by omega)
    (by rwa [Nat.add_sub_of_le hu, Nat.add_sub_of_le hv])

theorem Tracks.separated {cap : ℤ} (h : Tracks c A (l ++ r)) (hs : Separate cap l r)
    {u v : ℕ} (hu : A ≤ u) (hu' : u < A + (l ++ r).length)
    (hv : A ≤ v) (hv' : v < A + (l ++ r).length) (he : c.corner u = c.corner v)
    (hx : c.label (c.corner u) ≤ cap) : u < A + l.length ↔ v < A + l.length := by
  have hh := h.eq hu hu' hv hv' he
  rw [h.label hu hu'] at hx
  constructor
  · intro h₁
    by_contra! h₂
    rw [List.getElem_append_left (by omega : u - A < l.length),
      List.getElem_append_right (by omega : l.length ≤ v - A)] at hh
    rw [List.getElem_append_left (by omega : u - A < l.length)] at hx
    exact (not_lt_of_ge hx) (hs _ (List.getElem_mem _) (by rw [hh]; exact List.getElem_mem _))
  · intro h₂
    by_contra! h₁
    rw [List.getElem_append_left (by omega : v - A < l.length),
      List.getElem_append_right (by omega : l.length ≤ u - A)] at hh
    rw [List.getElem_append_right (by omega : l.length ≤ u - A)] at hx
    exact (not_lt_of_ge hx) (hs _ (by rw [hh]; exact List.getElem_mem _) (List.getElem_mem _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
