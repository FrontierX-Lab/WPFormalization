import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalPieces

/-! Swaps cannot leave a child interval. A swap across it belongs to the root. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}

def Fence (C : CyclicLabelledContour V) (a b p q : ℕ) : Prop :=
  (∀ u v, p ≤ u → u ≤ q → a ≤ v → v ≤ b → C.corner u = C.corner v → p ≤ v ∧ v ≤ q) ∧
  (∀ u v, a ≤ u → u < p → q < v → v ≤ b → C.corner u = C.corner v → C.corner u = C.corner a)

private theorem fence_list (l m r : List Site) (hl : 0 < l.length)
    (hd : List.Disjoint m l) (hd' : List.Disjoint m r)
    (hs : ∀ w ∈ l, w ∈ r → w = l[0])
    (ht : Tracks C a (l ++ m ++ r)) (hr : Reads C a (l ++ m ++ r))
    {p q : ℕ} (hp : p = a + l.length) (hq : q + 1 = p + m.length)
    (hb : b + 1 = q + 1 + r.length) : Fence C a b p q := by
  have hlen : a + (l ++ m ++ r).length = b + 1 := by
    rw [List.length_append, List.length_append]
    omega
  have hlen' : (l ++ m).length = l.length + m.length := List.length_append
  constructor
  · intro u v hu hu' hv hv' he
    have h := ht.eq (by omega : a ≤ u) (by omega) hv (by omega) he
    rw [List.getElem_append_left (by omega : u - a < (l ++ m).length),
      List.getElem_append_right (by omega : l.length ≤ u - a)] at h
    by_cases hc : v < p
    · rw [List.getElem_append_left (by omega : v - a < (l ++ m).length),
        List.getElem_append_left (by omega : v - a < l.length)] at h
      exact (hd (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)).elim
    by_cases hw : q < v
    · rw [List.getElem_append_right (by omega : (l ++ m).length ≤ v - a)] at h
      exact (hd' (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)).elim
    omega
  · intro u v hu hu' hv hv' he
    have h := ht.eq hu (by omega) (by omega : a ≤ v) (by omega) he
    rw [List.getElem_append_left (by omega : u - a < (l ++ m).length),
      List.getElem_append_left (by omega : u - a < l.length),
      List.getElem_append_right (by omega : (l ++ m).length ≤ v - a)] at h
    have hh := hr (u - a) (by omega) 0 (by omega) (by
      rw [List.getElem_append_left (by omega : u - a < (l ++ m).length),
        List.getElem_append_left (by omega : u - a < l.length),
        List.getElem_append_left (by omega : 0 < (l ++ m).length),
        List.getElem_append_left hl]
      exact hs _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _))
    rwa [Nat.add_sub_of_le hu, Nat.add_zero] at hh

theorem Piece.split (h : Piece C a b x (graft l i t r)) :
    ∃ p q, a < p ∧ p ≤ q ∧ q < b ∧ Piece C a (p - 1) x l ∧
      Piece C p q (offspring x i) t ∧ Piece C (q + 1) b x r ∧ Fence C a b p q := by
  obtain ⟨f, g, _, _, he, hl, hr, hs⟩ := ordered_sites l i t r x
  obtain ⟨hu, hv, hw⟩ := h.parts
  obtain ⟨hb, ht, hd⟩ := h
  rw [he] at ht hd
  rw [graft_size] at hb
  refine ⟨_, _, ?_, ?_, ?_, hu, hv, hw, fence_list _ _ _ (by rw [sites_size]; omega)
    hl hr ?_ ht hd ?_ ?_ ?_⟩
  · omega
  · omega
  · omega
  · rw [sites_first]
    exact hs
  · rw [sites_size]
    omega
  · rw [List.length_map, sites_size]
    omega
  · rw [List.length_map, sites_size]
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
