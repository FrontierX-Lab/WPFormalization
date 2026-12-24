import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSuccessor
import Batteries.Tactic.OpenPrivate

/-! A low path crossing an unrolled interval traps all its visible vertices.
Between two successive edges, a corner change at a low vertex cannot pass a
visible corner. A successor edge that passes it contains its descent. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

open private CyclicLabelledContour.exists_walk_to_first_corner_at_level from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSuccessor

variable {V : Type} (c : CyclicLabelledContour V)

def VisibleAt (B : ℕ) (H : ℤ) (k : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ k → k ≤ b → b ≤ B → c.corner a = c.corner b → H < c.label (c.corner a)

def VisibleSet (B left right : ℕ) (H top : ℤ) : Set V :=
  {v | c.label v ≤ top ∧ ∃ k : ℕ, left ≤ k ∧ k ≤ right ∧ c.corner k = v ∧ VisibleAt c B H k}

def LowCrossing (B left right N : ℕ) (low high : ℤ) (s t : ℕ → ℕ) : Prop :=
  s 0 ≤ left ∧ right ≤ t N ∧
  (∀ j ≤ N, s j ≤ B ∧ t j ≤ B ∧ c.corner (s j) = c.corner (t j) ∧
    low ≤ c.label (c.corner (s j)) ∧ c.label (c.corner (s j)) ≤ high) ∧
  (∀ j < N, c.IsSuccessorCorner (t j) (s (j + 1)) ∨ c.IsSuccessorCorner (s (j + 1)) (t j))

variable {c} {B left right N : ℕ} {low high top : ℤ} {s t : ℕ → ℕ}

theorem crossing_passes (h : LowCrossing c B left right N low high s t)
    {k : ℕ} (hl : left ≤ k) (hr : k ≤ right) (hk : VisibleAt c B high k) :
    ∃ j < N, t j < k ∧ k ≤ s (j + 1) ∧ c.IsSuccessorCorner (t j) (s (j + 1)) := by
  have hchange (j : ℕ) (hj : j ≤ N) (he : s j ≤ k) : t j < k := by
    obtain ⟨_, ht, hc, _, hh⟩ := h.2.2.1 j hj
    exact lt_of_not_ge fun hkt => hh.not_gt (hk _ _ he hkt ht hc)
  by_contra hno
  have ht (j : ℕ) (hj : j ≤ N) : t j < k := by
    induction j with
    | zero => exact hchange 0 hj (h.1.trans hl)
    | succ j ih =>
      have hj' : j < N := hj
      have hu := ih hj'.le
      apply hchange _ hj
      by_contra! hv
      rcases h.2.2.2 j hj' with hf | hb
      · exact hno ⟨j, hj', hu, hv.le, hf⟩
      exact (hu.trans hv).not_ge hb.1.le
  exact (ht N le_rfl).not_ge (hr.trans h.2.1)

theorem crossing_walk (h : LowCrossing c B left right N low high s t)
    (j : ℕ) (hj : j ≤ N) :
    ∃ p : c.successorGraph.Walk (some (c.corner (s 0))) (some (c.corner (s j))),
      p.length = j := by
  induction j with
  | zero => exact ⟨.nil, rfl⟩
  | succ j ih =>
    have hj' : j < N := hj
    obtain ⟨p, hp⟩ := ih hj'.le
    have he : c.successorGraph.Adj (some (c.corner (s j))) (some (c.corner (s (j + 1)))) := by
      rw [(h.2.2.1 j hj'.le).2.2.1]
      rcases h.2.2.2 j hj' with ha | hb
      · exact Or.inl ⟨_, _, rfl, rfl, ha⟩
      exact Or.inr ⟨_, _, rfl, rfl, hb⟩
    exact ⟨p.append (.cons he .nil), by simp [hp]⟩

theorem visible_dist (h : LowCrossing c B left right N low high s t)
    {v : V} (hv : v ∈ VisibleSet c B left right high top) :
    (c.successorGraph.dist (some (c.corner (s 0))) (some v) : ℤ) ≤ N + top - low := by
  obtain ⟨hlabel, k, hl, hr, rfl, hk⟩ := hv
  obtain ⟨j, hj, ht, hs, he⟩ := crossing_passes h hl hr hk
  obtain ⟨p, hp⟩ := crossing_walk h (j + 1) hj
  have hf (l : ℕ) (hkl : k ≤ l) (hl : l < s (j + 1)) :
      c.label (c.corner (s (j + 1))) < c.label (c.corner l) := by
    have h₁ := he.2.1
    have h₂ := he.2.2 l (ht.trans_le hkl) hl
    omega
  obtain ⟨q, hq⟩ :=
    CyclicLabelledContour.exists_walk_to_first_corner_at_level c _ _ hs hf
  have hd := c.successorGraph.dist_le (p.append q.reverse)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp] at hd
  have hh := (h.2.2.1 (j + 1) hj).2.2.2.1
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
