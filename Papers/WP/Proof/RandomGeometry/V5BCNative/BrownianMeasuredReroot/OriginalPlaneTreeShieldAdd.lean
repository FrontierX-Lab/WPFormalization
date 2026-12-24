import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSequence

/-! Disjoint ordered obstructions in the same label band have additive
crossing costs. The two lifts at the joining vertex need not coincide. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b l r u v N R T : ℕ} {low high : ℤ}

theorem Shield.widen (h : Shield c E a b l r low high R)
    (hl : u ≤ l) (hr : r ≤ v) (ht : T ≤ R) : Shield c E a b u v low high T := by
  intro D hD s t hm hc
  exact h D (hD.trans ht) s t hm ⟨hc.1.trans hl, hr.trans hc.2.1, hc.2.2⟩

theorem Shield.join (h : Shield c E a b l r low high R)
    (h' : Shield c E a b u v low high T) (hru : r ≤ u) (huv : u ≤ v) :
    Shield c E a b l v low high (R + T) := by
  intro D hD s t hm hc
  rcases le_or_gt D R with ht | ht
  · exact h D ht s t hm ⟨hc.1, (hru.trans huv).trans hc.2.1, hc.2.2⟩
  have hr : t R < r := by
    by_contra! hr
    exact h R le_rfl s t (fun j hj => hm j (hj.trans ht.le))
      ⟨hc.1, hr, fun j hj => hc.2.2.1 _ (hj.trans ht.le),
        fun j hj => hc.2.2.2 _ (hj.trans ht)⟩
  let s' (j : ℕ) := if j = 0 then t R else s (R + j)
  let t' (j : ℕ) := t (R + j)
  apply h' (D - R) (by omega) s' t'
  · intro j hj
    unfold s' t'
    split
    · next he =>
      subst j
      have hh := hm R ht.le
      rw [Nat.add_zero]
      exact ⟨hh.2.2.1, hh.2.2.2, hh.2.2⟩
    exact hm _ (by omega)
  refine ⟨by simp only [s', ite_eq_left rfl]; exact hr.le.trans hru,
    by unfold t'; rw [Nat.add_sub_of_le ht.le]; exact hc.2.1, ?_, ?_⟩
  · intro j hj
    unfold s' t'
    split
    · next he =>
      subst j
      obtain ⟨_, ht, he, hl, hu⟩ := hc.2.2.1 R ht.le
      rw [Nat.add_zero]
      rw [he] at hl hu
      exact ⟨ht, ht, rfl, hl, hu⟩
    exact hc.2.2.1 _ (by omega)
  intro j hj
  unfold s' t'
  rw [ite_eq_right (Nat.succ_ne_zero _)]
  exact hc.2.2.2 (R + j) (by omega)

theorem LowCrossing.drift {s t : ℕ → ℕ} (h : LowCrossing c E l r N low high s t)
    (j : ℕ) (hj : j ≤ N) :
    c.label (c.corner (s 0)) - j ≤ c.label (c.corner (s j)) ∧
    c.label (c.corner (s j)) ≤ c.label (c.corner (s 0)) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ := ih (Nat.le_of_succ_le hj)
    have he := (h.2.2.1 j (Nat.le_of_succ_le hj)).2.2.1
    rcases h.2.2.2 j hj with h₁ | h₁
    · have hh := h₁.2.1
      rw [← he] at hh
      omega
    have hh := h₁.2.1
    rw [← he] at hh
    omega

theorem shield_of_bands (h : ∀ x : ℤ, low ≤ x → x ≤ high →
    ∃ p : ℤ, p - 2 * (R : ℤ) ≤ x - (R / 2 : ℕ) ∧ min high (x + (R / 2 : ℕ)) ≤ p ∧
      Shield c E a b l r (p - 2 * R) p R) :
    Shield c E a b l r low high (R / 2) := by
  intro D hD s t hm hc
  obtain ⟨_, _, _, hl, hu⟩ := hc.2.2.1 0 (Nat.zero_le _)
  obtain ⟨p, hp, hp', hh⟩ := h _ hl hu
  apply hh D (by omega) s t hm
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2⟩
  intro j hj
  obtain ⟨hs, ht, he, _, hhi⟩ := hc.2.2.1 j hj
  obtain ⟨h₁, h₂⟩ := hc.drift j hj
  exact ⟨hs, ht, he, by omega, by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
