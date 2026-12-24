import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnSite

/-! Re-rooting at an arbitrary index of a periodic labelled contour.
Any equality of physical vertices remains an equality of addresses. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility
variable {V : Type} {c : CyclicLabelledContour V} {A : ℕ}
  {l : List Site} {t : Forest} {x : ℤ}

theorem Tracks.tailMap (h : Tracks c A l) {f : Site → Site} (hf : ∀ a, (f a).2 = a.2) :
    Tracks c (A + 1) (l.tail.map f) := by
  intro i hi
  have hn : i + 1 < l.length := by
    rw [List.length_map, List.length_tail] at hi
    omega
  rw [List.getElem_map, List.getElem_tail, hf, show A + 1 + i = A + (i + 1) by omega]
  refine ⟨(h _ hn).1, ?_⟩
  intro j hj he
  have hm : j + 1 < l.length := by
    rw [List.length_map, List.length_tail] at hj
    omega
  rw [show A + 1 + j = A + (j + 1) by omega] at he
  rw [List.getElem_map, List.getElem_tail, (h _ hn).2 _ hm he]

theorem Tracks.close (h : Tracks c A l) (he : sites t x = l ++ [([], x)])
    (hs : 2 * t.numNodes = c.size) : Tracks c A (sites t x) := by
  have hl : l.length = c.size := by
    have hh := congrArg List.length he
    rw [sites_size, hs, List.length_append, List.length_singleton] at hh
    omega
  have fill (i : ℕ) (hi : i < (sites t x).length) :
      ∃ j, ∃ hj : j < l.length, c.corner (A + i) = c.corner (A + j) ∧ (sites t x)[i] = l[j] := by
    rcases lt_or_ge i l.length with hu | hu
    · exact ⟨i, hu, rfl, by simp only [he, List.getElem_append_left hu]⟩
    have hi' : i = 2 * t.numNodes := by rw [sites_size] at hi; omega
    have h₀ : 0 < l.length := hl.symm ▸ c.size_pos
    have hr := sites_first t x (by rw [sites_size]; omega)
    simp only [he, List.getElem_append_left h₀] at hr
    refine ⟨0, h₀, ?_, ?_⟩
    · rw [hi', hs, c.periodic, Nat.add_zero]
    · subst i
      exact (sites_last t x).trans hr.symm
  intro i hi
  obtain ⟨j, hj, he₁, hs₁⟩ := fill i hi
  rw [he₁, hs₁]
  refine ⟨(h _ hj).1, ?_⟩
  intro i' hi' he'
  obtain ⟨k, hk, he₂, hs₂⟩ := fill i' hi'
  exact ((h _ hj).2 _ hk (he'.trans he₂)).trans hs₂.symm

theorem Tracks.turn (h : Tracks c A (sites t x)) (hs : 2 * t.numNodes = c.size) :
    ∃ y, Tracks c (A + 1) (sites (turnRoot t) y) := by
  cases t with
  | nil =>
    have hh := c.size_pos
    rw [BinaryTree.numNodes] at hs
    omega
  | node i l r =>
    obtain ⟨f, hf, he⟩ := turnRoot_sites x i l r
    exact ⟨_, (h.tailMap hf).close he (by rw [turnRoot_size, hs])⟩

theorem Tracks.turns (h : Tracks c 0 (sites t x)) (hs : 2 * t.numNodes = c.size) (k : ℕ) :
    Tracks c k (sites (turnRoot^[k] t) (c.label (c.corner k))) := by
  induction k with
  | zero =>
    have hx : c.label (c.corner 0) = x := (AtSite.root 0 t x).label h
    rwa [hx, Function.iterate_zero_apply]
  | succ k ih =>
    obtain ⟨y, ht⟩ := ih.turn (by rw [turns_size, hs])
    have hy : c.label (c.corner (k + 1)) = y := (AtSite.root (k + 1) _ _).label ht
    rwa [hy, Function.iterate_succ_apply']

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
