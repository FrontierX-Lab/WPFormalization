import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrap
import Batteries.Tactic.OpenPrivate

/-! A descending edge which wraps past the final corner ends at the
first occurrence of its label. Its target can be reached by a fresh
descent from the zeroth corner. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private periodic_corner from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeVisit

variable {V : Type} {c : CyclicLabelledContour V}
  {N i j : ℕ} {v : V}

def Forward (c : CyclicLabelledContour V) (N : ℕ) (v : V) : Prop :=
  ∃ s t, Slide c c.size N s t ∧ s 0 = 0 ∧ c.corner (t N) = v

theorem Forward.start (c : CyclicLabelledContour V) : Forward c 0 (c.corner 0) :=
  ⟨fun _ => 0, fun _ => 0,
    ⟨fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    rfl, rfl⟩

theorem Forward.extend (h : Forward c N (c.corner i)) (he : c.IsSuccessorCorner i j)
    (hj : j ≤ c.size) : Forward c (N + 1) (c.corner j) := by
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  let u (k : ℕ) := if k ≤ N then s k else j
  let w (k : ℕ) := if k < N then t k else if k = N then i else j
  refine ⟨u, w, ⟨?_, ?_⟩, by simp [u, h₀], by simp [w]⟩
  · intro k hk
    rcases lt_trichotomy k N with h | h | h
    · simpa only [u, w, ite_eq_left h.le, ite_eq_left h] using hs.1 k h.le
    · subst k
      simp only [u, w, le_refl, ↓reduceIte, lt_self_iff_false]
      exact ⟨(hs.1 N le_rfl).1, he.1.le.trans hj, (hs.1 N le_rfl).2.2.trans ht⟩
    simp only [u, w, ite_eq_right h.not_ge, ite_eq_right h.not_gt, ite_eq_right h.ne']
    exact ⟨hj, hj, trivial⟩
  intro k hk
  rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with rfl | hv
  · simpa [u, w] using he
  simpa only [u, w, ite_eq_left hv, ite_eq_left (show k + 1 ≤ N from hv)] using hs.2 k hv

theorem forward_first (c : CyclicLabelledContour V) (hj : j ≤ c.size)
    (hl : c.label (c.corner j) = c.label (c.corner 0) - N)
    (hm : ∀ i < j, c.label (c.corner j) < c.label (c.corner i)) :
    Forward c N (c.corner j) := by
  induction N generalizing j with
  | zero =>
    have he : j = 0 := by
      by_contra! hh
      have := hm 0 (by omega)
      omega
    rw [he]
    exact Forward.start c
  | succ n ih =>
    have hj' : 0 < j := by
      by_contra! hh
      rw [show j = 0 by omega] at hl
      omega
    let S := (Finset.range j).filter fun i => c.label (c.corner i) ≤ c.label (c.corner j) + 1
    have hn : S.Nonempty := by
      have ht := c.label_step (j - 1)
      rw [Nat.sub_add_cancel hj'] at ht
      exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩⟩
    let i := S.min' hn
    have ht := Finset.mem_filter.mp (S.min'_mem hn)
    have hij : i < j := Finset.mem_range.mp ht.1
    have hi : c.label (c.corner i) = c.label (c.corner j) + 1 :=
      le_antisymm ht.2 (hm _ hij)
    have h₁ (k : ℕ) (hk : k < i) : c.label (c.corner i) < c.label (c.corner k) := by
      by_contra! hh
      exact hk.not_ge (S.min'_le k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hk.trans hij), hh.trans_eq hi⟩))
    refine (ih (hij.le.trans hj) (by omega) h₁).extend ⟨hij, hi.symm, ?_⟩ hj
    intro k _ hk
    rw [hi]
    exact hm _ hk

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
