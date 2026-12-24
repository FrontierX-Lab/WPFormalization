import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldGroup

/-! For a concatenated sequence of prescribed side branches, the cost is
linear in the number of complete groups, uniformly in the crossing height. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b K R G : ℕ} {l r : ℕ → ℕ}

theorem wallPattern_length (K R G : ℕ) : (wallPattern K R G).length = G * groupSize K := by
  simp [wallPattern]

theorem wallPattern_get (K R G g i : ℕ) (hi : i < groupSize K)
    (h : g * groupSize K + i < (wallPattern K R G).length) :
    (wallPattern K R G)[g * groupSize K + i] = stripLevel K R i := by
  simp [wallPattern, Nat.add_mod, Nat.mod_eq_of_lt hi]

private theorem shield_groups {T : ℕ} (hg : 0 < G)
    (hv : ∀ i < G, r i ≤ r 0)
    (ho : ∀ i < G, l i ≤ r i) (hr : ∀ i < G, i + 1 < G → r (i + 1) ≤ l i)
    (hh : ∀ i < G, Shield c E a b (l i) (r i)
      (-3 * stripHeight K R) (stripHeight K R) T) :
    Shield c E a b (l (G - 1)) (r 0) (-3 * stripHeight K R) (stripHeight K R) (G * T) := by
  have h (g : ℕ) (h₁ : 0 < g) (h₂ : g ≤ G) :
      Shield c E a b (l (g - 1)) (r 0) (-3 * stripHeight K R) (stripHeight K R) (g * T) := by
    induction g, h₁ using Nat.le_induction with
    | base =>
      rw [Nat.succ_mul, Nat.zero_mul, zero_add]
      exact hh 0 hg
    | succ g hpos ih =>
      rw [Nat.succ_sub_one, Nat.succ_mul, add_comm]
      have he := hr (g - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hpos] at he
      exact (hh g h₂).join (ih (Nat.le_of_succ_le h₂)) he
        ((ho _ (by omega)).trans (hv _ (by omega)))
  exact h G hg le_rfl

theorem shield_of_pattern (hR : 2 ≤ R) (hG : 0 < G)
    (hu : ∀ i (hi : i < (wallPattern K R G).length),
      a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧
      Shield c E a b (l i) (r i)
        ((wallPattern K R G)[i] - 2 * R) (wallPattern K R G)[i] R)
    (hr : ∀ i j, i < j → j < (wallPattern K R G).length → r j ≤ l i) :
    Shield c E a b (l ((wallPattern K R G).length - 1)) (r 0)
      (-3 * stripHeight K R) (stripHeight K R) (G * (R / 2)) := by
  let M := groupSize K
  have hM : 0 < M := by unfold M groupSize; omega
  let last (g : ℕ) := g * M + (M - 1)
  let first (g : ℕ) := g * M
  have hj (g : ℕ) (hg : g < G) (i : ℕ) (hi : i < M) :
      g * M + i < (wallPattern K R G).length := by
    rw [wallPattern_length]
    exact (Nat.add_lt_add_left hi _).trans_le
      ((Nat.succ_mul g M).ge.trans (Nat.mul_le_mul_right M hg))
  have hlast (g : ℕ) (hg : g < G) : last g < (wallPattern K R G).length :=
    hj _ hg _ (by omega)
  have hfirst (g : ℕ) (hg : g < G) : first g < (wallPattern K R G).length :=
    hj _ hg 0 hM
  have he (i j : ℕ) (hi : i ≤ j)
      (hj : j < (wallPattern K R G).length) :
      l j ≤ l i ∧ r j ≤ r i := by
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨le_rfl, le_rfl⟩
    have hh := hr i j hi hj
    exact ⟨(hu _ hj).2.1.le.trans hh, hh.trans (hu _ (hi.trans hj)).2.1.le⟩
  have hf : first 0 = 0 := zero_mul _
  have hl : (wallPattern K R G).length - 1 = last (G - 1) := by
    rw [wallPattern_length]
    have hw := Nat.succ_mul (G - 1) M
    rw [show (G - 1).succ = G by omega] at hw
    change G * M - 1 = (G - 1) * M + (M - 1)
    omega
  rw [hl, ← hf]
  refine shield_groups (l := fun g => l (last g)) (r := fun g => r (first g))
    hG (fun g hg => (he _ _ (by rw [hf]; omega) (hfirst g hg)).2) ?_ ?_ ?_
  · intro g hg
    exact (he _ _ (show first g ≤ last g from Nat.le_add_right _ _)
      (hlast g hg)).1.trans (hu _ (hfirst g hg)).2.1.le
  · intro g _ hg
    exact hr _ _ (show last g < first (g + 1) by
      unfold last first
      rw [Nat.succ_mul]
      omega) (hfirst _ hg)
  intro g hg
  apply shield_of_group (by omega)
  intro i hi
  have hk := hj g hg i hi
  have hh := (hu _ hk).2.2.2
  rw [wallPattern_get K R G g i hi hk] at hh
  have h₁ : g * M + i ≤ last g := Nat.add_le_add_left (by omega) _
  have h₂ : first g ≤ g * M + i := Nat.le_add_right _ _
  exact hh.widen (he _ _ h₁ (hlast g hg)).1 (he _ _ h₂ hk).2 le_rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
