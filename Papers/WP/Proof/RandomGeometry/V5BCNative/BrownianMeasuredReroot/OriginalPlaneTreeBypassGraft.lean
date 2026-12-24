import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamNoLoop

/-! All repeated sites in an actual subtree map to the same vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {A B E K R G : ℕ}
    {l t r : Forest} {x cap D : ℤ} {i : Fin 3}

def Reads (c : CyclicLabelledContour V) (A : ℕ) (u : List Site) : Prop :=
  ∀ i (hi : i < u.length), ∀ j (hj : j < u.length),
    u[i] = u[j] → c.corner (A + i) = c.corner (A + j)

theorem reads_contour {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) :
    Reads (originalPlaneLabelledTreeContour hm q).contour 0
      (sites (originalPlaneSpatialTree q) 0) := by
  intro i hi j hj he
  rw [Nat.zero_add, Nat.zero_add]
  exact Subtype.ext ((corner_site hm q i hi).trans (he.trans (corner_site hm q j hj).symm))

theorem Reads.center {u v w : List Site} {f : Site → Site}
    (h : Reads c A (u ++ v.map f ++ w)) : Reads c (A + u.length) v := by
  intro i hi j hj he
  have hi' : u.length + i < (u ++ v.map f).length := by
    rw [List.length_append, List.length_map]
    omega
  have hj' : u.length + j < (u ++ v.map f).length := by
    rw [List.length_append, List.length_map]
    omega
  rw [Nat.add_assoc, Nat.add_assoc]
  apply h (u.length + i) (by rw [List.length_append]; omega) (u.length + j)
    (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hi', List.getElem_append_left hj',
    List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem_map, he]

theorem Reads.graft (h : Reads c A (sites (Width.graft l i t r) x)) :
    Reads c (A + 2 * l.numNodes + 1) (sites t (offspring x i)) := by
  obtain ⟨f, g, _, _, he, _, _⟩ := graft_sites l i t r (show x - 1 < x by omega)
  rw [he] at h
  have hh := h.center
  rwa [sites_size, ← Nat.add_assoc] at hh

theorem Reads.endpoints (h : Reads c A (sites t x)) :
    c.corner A = c.corner (A + 2 * t.numNodes) := by
  have hh := h 0 (by rw [sites_size]; omega) (2 * t.numNodes)
    (by rw [sites_size]; omega) (by rw [sites_first, sites_last])
  rwa [Nat.add_zero] at hh

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
