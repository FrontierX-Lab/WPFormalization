import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCrossingBall

/-! Restrict a crossing to an interval of the contour. The two endpoint
cuts are protected by the high common ancestor. An edge cannot jump the
whole interval because it contains a vertex below the crossing band. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V U : Type}

def WallSlot (c : CyclicLabelledContour V) (d : CyclicLabelledContour U)
    (A B E : ℕ) (shift low : ℤ) : Prop :=
  A + B ≤ E ∧
  (∀ j ≤ B, c.label (c.corner (A + j)) = d.label (d.corner j) + shift) ∧
  (∀ i ≤ B, ∀ j ≤ B, c.corner (A + i) = c.corner (A + j) → d.corner i = d.corner j) ∧
  ∃ k ≤ B, d.label (d.corner k) + shift < low

def ProtectedSlot (A B N : ℕ) (s t : ℕ → ℕ) : Prop :=
  ∀ j ≤ N, (s j ≤ A ↔ t j ≤ A) ∧ (A + B ≤ s j ↔ A + B ≤ t j)

variable {c : CyclicLabelledContour V} {d : CyclicLabelledContour U}
  {A B E l r N : ℕ} {shift low high : ℤ} {s t : ℕ → ℕ}

theorem WallSlot.succ {a b : ℕ} (h : WallSlot c d A B E shift low)
    (ha : A ≤ a) (hb : b ≤ A + B) (he : c.IsSuccessorCorner a b) :
    d.IsSuccessorCorner (a - A) (b - A) := by
  obtain ⟨hab, hl, hk⟩ := he
  have h₁ := h.2.1 (a - A) (by omega)
  have h₂ := h.2.1 (b - A) (by omega)
  rw [Nat.add_sub_of_le ha] at h₁
  rw [Nat.add_sub_of_le (ha.trans hab.le)] at h₂
  refine ⟨by omega, by omega, ?_⟩
  intro k hak hkb
  have h₃ := h.2.1 k (by omega)
  have h₄ := hk (A + k) (by omega) (by omega)
  omega

theorem WallSlot.no_jump (h : WallSlot c d A B E shift low)
    (hc : LowCrossing c E l r N low high s t)
    {j : ℕ} (hj : j < N) (hs : t j ≤ A) (ht : A + B ≤ s (j + 1)) : False := by
  obtain ⟨k, hk, hlow⟩ := h.2.2.2
  have h₀ := h.2.1 k hk
  have h₁ := (hc.2.2.1 j hj.le).2.2.2.1
  rw [(hc.2.2.1 j hj.le).2.2.1] at h₁
  have h₂ := (hc.2.2.1 (j + 1) hj).2.2.2.1
  have h₃ : t j < A + k := by
    by_contra! hn
    rw [show A + k = t j by omega] at h₀
    omega
  have h₄ : A + k < s (j + 1) := by
    by_contra! hn
    rw [show A + k = s (j + 1) by omega] at h₀
    omega
  rcases hc.2.2.2 j hj with he | he
  · have := he.2.2 _ h₃ h₄
    omega
  exact he.1.not_ge (h₃.trans h₄).le

private theorem select_indices {a b : ℕ} (hs : s 0 ≤ a) (ht : b ≤ s N)
    (hab : a < b) (hj : ∀ j < N, s j ≤ a → b ≤ s (j + 1) → False) :
    ∃ i m, i + 1 ≤ m ∧ m < N ∧ s i ≤ a ∧ b ≤ s (m + 1) ∧
      ∀ j, i < j → j ≤ m → a < s j ∧ s j < b := by
  let T := (Finset.range (N + 1)).filter fun j => b ≤ s j
  have hn : T.Nonempty := ⟨N, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ht⟩⟩
  let u := T.min' hn
  have hu : u ≤ N ∧ b ≤ s u := by
    simpa only [T, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using T.min'_mem hn
  have hu₀ : 0 < u := by
    by_contra! hf
    rw [show u = 0 by omega] at hu
    omega
  let L := (Finset.range u).filter fun j => s j ≤ a
  have hne : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀, hs⟩⟩
  let i := L.max' hne
  have hi : i < u ∧ s i ≤ a := by
    simpa only [L, Finset.mem_filter, Finset.mem_range] using L.max'_mem hne
  have hid : i + 1 < u := by
    by_contra! hf
    exact hj i (by omega) hi.2 (by rw [show i + 1 = u by omega]; exact hu.2)
  refine ⟨i, u - 1, by omega, by omega, hi.2, by rw [Nat.sub_add_cancel hu₀]; exact hu.2, ?_⟩
  intro j hij hju
  constructor
  · exact lt_of_not_ge fun h => hij.not_ge (L.le_max' j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩))
  exact lt_of_not_ge fun h => (show j < u by omega).not_ge
    (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩))

theorem WallSlot.indices (h : WallSlot c d A B E shift low)
    (hc : LowCrossing c E l r N low high s t)
    (hu : ProtectedSlot A B N s t)
    (hl : l ≤ A) (hr : A + B ≤ r) (hb : 0 < B) :
    ∃ i m, i + 1 ≤ m ∧ m < N ∧ t i ≤ A ∧ A + B ≤ s (m + 1) ∧
      ∀ j, i < j → j ≤ m →
        (A < s j ∧ s j < A + B) ∧ (A < t j ∧ t j < A + B) := by
  obtain ⟨i, m, him, hm, hi, he, hmid⟩ := select_indices
    (hc.1.trans hl) ((hu N le_rfl).2.mpr (hr.trans hc.2.1))
    (by omega) (fun j hj hf => h.no_jump hc hj ((hu j hj.le).1.mp hf))
  refine ⟨i, m, him, hm, (hu i (by omega)).1.mp hi, he, ?_⟩
  intro j hij hjm
  have hh := hmid j hij hjm
  obtain ⟨h₁, h₂⟩ := hu j (hjm.trans hm.le)
  exact ⟨hh, lt_of_not_ge (fun he => hh.1.not_ge (h₁.mpr he)),
    lt_of_not_ge (fun he => hh.2.not_ge (h₂.mpr he))⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
