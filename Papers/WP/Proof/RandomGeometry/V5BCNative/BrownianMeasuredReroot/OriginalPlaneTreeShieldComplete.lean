import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldList

/-! Retaining one extra group at each end prevents the entry and exit edges
from bypassing any of the interior groups. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b K R G : ℕ} {l r : ℕ → ℕ}

private theorem guard_level (K G : ℕ) (hR : 2 ≤ R) (g : ℕ) (hg : g < G) :
    ∃ hi : g * groupSize K < (wallPattern K R G).length,
      (wallPattern K R G)[g * groupSize K] - 2 * R ≤ -3 * stripHeight K R := by
  have hm : 0 < groupSize K := by unfold groupSize; omega
  have ht : g * groupSize K < (wallPattern K R G).length := by
    rw [wallPattern_length]
    exact Nat.mul_lt_mul_of_pos_right hg hm
  refine ⟨ht, ?_⟩
  have hw : (wallPattern K R G)[g * groupSize K] = stripLevel K R 0 :=
    wallPattern_get K R G g 0 hm ht
  rw [hw, stripLevel]
  simp only [Int.natCast_zero, zero_add, one_mul]
  omega

theorem shield_interior (hR : 2 ≤ R) (hG : 0 < G)
    (hu : ∀ i (hi : i < (wallPattern K R (G + 2)).length),
      a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧
      Shield c E a b (l i) (r i)
        ((wallPattern K R (G + 2))[i] - 2 * R) (wallPattern K R (G + 2))[i] R ∧
      ∃ j, l i ≤ j ∧ j ≤ r i ∧
        c.label (c.corner j) < (wallPattern K R (G + 2))[i] - 2 * R)
    (hr : ∀ i j, i < j → j < (wallPattern K R (G + 2)).length → r j ≤ l i) :
    ∃ u v, u ≤ v ∧
      (∃ i, a ≤ i ∧ i ≤ u ∧ c.label (c.corner i) < -3 * stripHeight K R) ∧
      (∃ i, v ≤ i ∧ i ≤ b ∧ c.label (c.corner i) < -3 * stripHeight K R) ∧
      Shield c E a b u v (-3 * stripHeight K R) (stripHeight K R) (G * (R / 2)) := by
  let M := groupSize K
  let P := wallPattern K R G
  let Q := wallPattern K R (G + 2)
  have hm : 0 < M := by unfold M groupSize; omega
  have hp : P.length = G * M := wallPattern_length _ _ _
  have hq : Q.length = G * M + M + M := by
    unfold Q
    rw [wallPattern_length, Nat.succ_mul, Nat.succ_mul]
  have hp' : 0 < P.length := hp.symm ▸ Nat.mul_pos hG hm
  have hs (i : ℕ) (hi : i < P.length) : M + i < Q.length := by omega
  have he (i : ℕ) (hi : i < P.length) : Q[M + i]'(hs i hi) = P[i] := by
    simp [Q, P, wallPattern, M]
  let j := M + (P.length - 1)
  have hj : j < Q.length := hs _ (by omega)
  refine ⟨l j, r (M + 0), ?_, ?_, ?_, ?_⟩
  · rcases (show M + 0 ≤ j from Nat.le_add_right _ _).eq_or_lt with h | h
    · rw [h]
      exact (hu _ hj).2.1.le
    exact ((hu _ hj).2.1.le.trans (hr _ _ h hj)).trans (hu _ (hs 0 hp')).2.1.le
  · obtain ⟨hi, ht⟩ := guard_level K (G + 2) hR (G + 1) (by omega)
    obtain ⟨ha, _, _, _, k, hl, hh, hk⟩ := hu _ hi
    have hj' : j < (G + 1) * groupSize K := by
      unfold j
      change M + (P.length - 1) < (G + 1) * M
      rw [Nat.succ_mul]
      omega
    exact ⟨k, ha.trans hl, hh.trans (hr _ _ hj' hi), hk.trans_le ht⟩
  · obtain ⟨hi, ht⟩ := guard_level K (G + 2) hR 0 (by omega)
    obtain ⟨_, _, hb, _, k, hl, hh, hk⟩ := hu _ hi
    have hj' : 0 * groupSize K < M + 0 := by rw [zero_mul]; exact hm
    exact ⟨k, (hr _ _ hj' (hs 0 hp')).trans hl, hh.trans hb, hk.trans_le ht⟩
  apply shield_of_pattern (l := fun i => l (M + i)) (r := fun i => r (M + i)) hR hG
  · intro i hi
    obtain ⟨ha, hb, hc, hh, _⟩ := hu _ (hs i hi)
    rw [he i hi] at hh
    exact ⟨ha, hb, hc, hh⟩
  intro i j hij hj
  exact hr _ _ (Nat.add_lt_add_left hij _) (hs _ hj)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
