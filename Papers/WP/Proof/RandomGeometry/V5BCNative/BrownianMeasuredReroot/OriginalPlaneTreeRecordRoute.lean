import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordLeft

/-! Every descending route in the original labelled tree ends at a
candidate record, including when the route chooses different corners
of the same vertex between successive edges. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A N : ℕ} {s t : ℕ → ℕ} {x : ℤ} {u : Forest} {q : Site} {locked : Bool}

theorem Endpoint.mem (h : Endpoint c E a b A u x locked q) : q ∈ records u x locked := by
  classical
  induction u generalizing A x locked q with
  | nil =>
    obtain ⟨_, _, _, _, _, hr, hs, _, ht⟩ := h
    have hv := ht.bounds
    rw [BinaryTree.numNodes] at hv
    have he : q = ([], x) := ht.unique (by
      rw [show _ = A from le_antisymm (by omega) hv.1]
      exact AtSite.root A .nil x)
    have hx := (ht.label hr.2.2.1).symm.trans hs.finish
    rw [he] at hx
    change x = 0 at hx
    simp [he, records, hx]
  | node i l r hl hr =>
    obtain ⟨hx, hq, hh⟩ := h.level
    rcases hx.eq_or_lt with rfl | hx
    · simp [records, hh rfl]
    rw [records, ite_eq_left hx, Finset.mem_union]
    obtain ⟨p, n, s, t, hp, hg, hs, he, ht⟩ := h
    rcases ht.split with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact (hx.ne' hq).elim
    · exact Or.inl (Finset.mem_image.mpr ⟨v, hl (left_endpoint hp hg hs he hv), rfl⟩)
    obtain ⟨hw, hz⟩ := right_endpoint hp hg hs he hv
    exact Or.inr (by rw [ite_eq_left hw]; exact Finset.mem_image.mpr ⟨v, hr hz, rfl⟩)

theorem slide_mem (h : Tracks c 0 (sites u x))
    (ht : Travel c E 0 E (x - 1) N s t) (h₀ : s 0 = 0)
    (hu : 2 * u.numNodes = E) (hv : AtSite 0 u x (t N) q) :
    q ∈ records u x false := by
  have hr := h.region (x - 1)
  rw [Nat.zero_add, hu] at hr
  have he : c.corner 0 = c.corner (t 0) :=
    (congrArg c.corner h₀.symm).trans (ht.1.1 0 (Nat.zero_le _)).2.2
  have hh := AtSite.of_root h (Nat.zero_le _) (by rw [Nat.zero_add, hu]; exact
    (ht.1.1 0 (Nat.zero_le _)).2.1) he
  exact Endpoint.mem ⟨x - 1, N, s, t, by omega, hr, ht, Or.inr ⟨rfl, hh⟩, hv⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
