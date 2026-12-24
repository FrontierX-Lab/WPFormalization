import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordRight

/-! For a lower first child we may remove one edge of the descent.
That edge ends either before the child or at its very first corner. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A N : ℕ} {s t : ℕ → ℕ} {x cap : ℤ}
  {l r : Forest} {i : Fin 3} {q : Site} {locked : Bool}

theorem Travel.enter_child (hr : Region c a b x A l x)
    (h : Travel c E a b x (N + 1) s t) (h₀ : t 0 < A)
    (hz : c.label (c.corner (s 0)) = x + 1)
    (ht : t (N + 1) ≤ A + 2 * l.numNodes) :
    Entry A l x false (t 1) := by
  have hh : c.label (c.corner A) = x :=
    (AtSite.root A l x).label hr.2.2.1
  have he : s 1 ≤ A := by
    by_contra! hn
    have hu := (h.1.2 0 (Nat.zero_lt_succ _)).2.2 A h₀ hn
    have hv := (h.1.2 0 (Nat.zero_lt_succ _)).2.1
    rw [Nat.zero_add] at hv
    rw [(h.1.1 0 (Nat.zero_le _)).2.2] at hz
    omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.1 1 (by omega)
  have hm := (h.1.1 1 (by omega)).2.2
  have hn := hr.2.2.2.1 _ _ h₁ h₂ h₃ h₄ hm (h.bound (by omega) (by omega))
  rcases he.lt_or_eq with hv | hv
  · exact Or.inl (hn.mp hv)
  have hu : t 1 < A + 2 * l.numNodes + 1 :=
    h.before hr.2.2.2.2 (by omega) (by omega)
  exact Or.inr ⟨rfl, AtSite.of_root hr.2.2.1 (by omega) (by omega) (hv ▸ hm)⟩

theorem left_endpoint (hp : cap < x) (hr : Region c a b cap A (.node i l r) x)
    (h : Travel c E a b cap N s t) (he : Entry A (.node i l r) x locked (t 0))
    (ht : AtSite (A + 1) l (offspring x i) (t N) q) :
    Endpoint c E a b (A + 1) l (offspring x i) (i == 1) q := by
  have h₁ := (hr.children hp).1
  have ht' : t N < A + 1 + 2 * l.numNodes + 1 := Nat.lt_succ_of_le ht.bounds.2
  have hv := he.before (h.before h₁.2.2.2.2 ht' (Nat.zero_le _))
  rcases lt_or_ge cap (offspring x i) with hx | hx
  · exact ⟨cap, N, s, t, hx, h₁, h, Or.inl (by omega), ht⟩
  have hi : i = 0 := by unfold offspring at hx; omega
  have hy : offspring x i = cap := by unfold offspring at hx ⊢; omega
  by_cases hz : c.label (c.corner (s 0)) ≤ cap
  · exact ⟨cap - 1, N, s, t, by omega, h₁.reduce (by omega),
      ⟨h.1, h.2.1, h.2.2.1, by omega⟩, Or.inl (by omega), ht⟩
  have hstart : c.label (c.corner (s 0)) = cap + 1 := by have := h.2.2.2; omega
  cases N with
  | zero => exact (not_lt_of_ge ht.bounds.1 (by omega)).elim
  | succ n =>
    rw [hy] at h₁ ht ⊢
    rw [hi, show ((0 : Fin 3) == 1) = false from rfl]
    exact ⟨cap - 1, n, _, _, by omega, h₁.reduce (by omega), h.tail,
      h.enter_child h₁ (by omega) hstart ht.bounds.2, ht⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
