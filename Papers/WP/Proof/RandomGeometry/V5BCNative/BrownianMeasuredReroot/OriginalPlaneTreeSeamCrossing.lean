import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamLift

/-! A barrier in a subtree rules out every crossing of the ambient contour. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {c : CyclicLabelledContour V} {E N M a b u v : ℕ}
    {low high cap : ℤ} {s t : ℕ → ℕ}

theorem blocked_of_shield (hl : Anchor c 0 E cap a) (hr : Anchor c 0 E cap (b + 1))
    (hh : cap ≤ high) (hb : Shield c E a b u v low high M)
    (h₀ : b ≤ E) (huv : u ≤ v)
    (hleft : ∃ i, a ≤ i ∧ i ≤ u ∧ c.label (c.corner i) < low)
    (hright : ∃ j, v ≤ j ∧ j ≤ b ∧ c.label (c.corner j) < low) :
    Blocked c E low cap M := by
  intro N hn s t hc
  obtain ⟨i, hi, hi', hi''⟩ := hleft
  obtain ⟨j, hj, hj', hj''⟩ := hright
  have hstart : s 0 ≤ u := le_of_not_ge fun h => hi''.not_ge (hc.2.1 i (hi'.trans h))
  have hend : v ≤ t N := le_of_not_ge fun h =>
    hj''.not_ge (hc.2.2 j (h.trans hj) (hj'.trans h₀))
  have h : LowCrossing c E u v N low cap s t := ⟨hstart, hend, hc.1.2.2⟩
  let active (k : ℕ) := ∃ m ≤ k, s m ≤ u ∧ ∀ p, m ≤ p → p ≤ k → a ≤ s p ∧ s p ≤ b
  have split (k : ℕ) (hk : k ≤ N) (hsk : s k ≤ b) (ha : s k ≤ u ∨ active k) :
      t k < v ∧ (t k < a ∨ active k) := by
    by_cases hk' : s k < a
    · have hka : t k < a := by
        have := (protected_strip h hl hr hk).1
        omega
      exact ⟨by omega, Or.inl hka⟩
    have hac : active k := by
      rcases ha with hsk' | ha
      · exact ⟨k, le_rfl, hsk', fun p hp hpk => by rw [le_antisymm hpk hp]; omega⟩
      exact ha
    refine ⟨?_, Or.inr hac⟩
    obtain ⟨m, hm, hm', hp⟩ := hac
    exact protected_interval h hl hr hh hn hb hm hk hm' hp
  have sweep (k : ℕ) (hk : k ≤ N) : t k < v ∧ (t k < a ∨ active k) := by
    induction k with
    | zero => exact split 0 hk (by omega) (Or.inl hstart)
    | succ k ih =>
      obtain ⟨ht, hact⟩ := ih (by omega)
      have hk' : s (k + 1) ≤ b := le_of_not_ge fun hs =>
        h.no_skip hj'' (show k < N from hk) (ht.le.trans hj) (hj'.trans hs)
      apply split _ hk hk'
      rcases hact with ha | ⟨m, hm, hmu, hp⟩
      · exact Or.inl (le_of_not_ge fun hs =>
          h.no_skip hi'' (show k < N from hk) (ha.le.trans hi) (hi'.trans hs))
      by_cases hs : s (k + 1) ≤ u
      · exact Or.inl hs
      refine Or.inr ⟨m, by omega, hmu, ?_⟩
      intro p hp' hpk
      rcases hpk.eq_or_lt with rfl | hpk
      · omega
      exact hp p hp' (by omega)
  exact (sweep N le_rfl).1.not_ge hend

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
