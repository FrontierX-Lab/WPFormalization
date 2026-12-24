import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineDecay

/-! A branch success estimate is needed only in a finite range of labels.
Above the range the bare hitting mass controls the additive error. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {x L Y : ℤ} {p : ℝ}

theorem restricted_total_le_two (P : Forest → Prop) (n : ℕ) :
    restrictedTotal P n ≤ 2 := by
  rw [← treeWeight_sum.tsum_eq]
  refine le_trans ?_ (treeWeight_sum.summable.sum_le_tsum (trees n)
    (fun t _ => (treeWeight_pos t).le))
  refine Finset.sum_le_sum fun t _ => ?_
  unfold markedMass
  split
  · exact le_rfl
  exact (treeWeight_pos _).le

theorem hit_antitone (hy : 0 ≤ Y) (hyx : Y ≤ x) : hitMass x ≤ hitMass Y := by
  rw [hit_formula hy, hit_formula (hy.trans hyx)]
  have h₀ : 0 ≤ (Y : ℝ) := by exact_mod_cast hy
  have h₁ : (Y : ℝ) ≤ x := by exact_mod_cast hyx
  gcongr
  linarith

private theorem additive_step (hL : 0 ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x)
    {b : ℝ} (h₀ : 0 ≤ b) (hb : b ≤ 2 - 12 * p / (x : ℝ) ^ 2) (Y : ℤ) :
    ((∑ i : Fin 3, (barrier p L (offspring x i) + hitMass Y)) * b +
      (∑ i : Fin 3, base (offspring x i - 1)) * (barrier p L x + hitMass Y)) / 12 ≤
        barrier p L x + hitMass Y := by
  have h₂ : b ≤ 2 := hb.trans (sub_le_self _ (by positivity))
  have h₃ : (∑ i : Fin 3, base (offspring x i - 1)) ≤ 6 := by
    have h (i : Fin 3) : base (offspring x i - 1) ≤ 2 :=
      (cap_bounds _).1.trans (cap_bounds _).2
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
    norm_num
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith only [barrier_step hL hp hp' hx h₀ hb,
    mul_le_mul_of_nonneg_right h₂ (hit_nonneg Y),
    mul_le_mul_of_nonneg_right h₃ (hit_nonneg Y)]

theorem truncated_barrier (Q : ℤ → Forest → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (hQ : ∀ x : ℤ, L < x → x ≤ Y → ∀ n,
      restrictedTotal (Q x) n ≤ 2 - 12 * p / (x : ℝ) ^ 2)
    (n : ℕ) (hx : 0 ≤ x) : survivingMass Q L n x ≤ barrier p L x + hitMass Y := by
  induction n generalizing x with
  | zero =>
    simpa [survivingMass, restrictedTotal, trees] using
      add_nonneg (barrier_nonneg (p := p) hL hx) (hit_nonneg Y)
  | succ n ih =>
    rcases le_or_gt x L with h | h
    · exact ((surviving_le_hit Q L _ x).trans
        (barrier_boundary hp hx h)).trans (le_add_of_nonneg_right (hit_nonneg Y))
    rcases le_or_gt x Y with hy | hy
    · have hi (i : Fin 3) : 0 ≤ offspring x i := by unfold offspring; omega
      rw [surviving_step Q hL h]
      refine le_trans ?_ (additive_step hL hp hp' (hL.trans_lt h)
        (restricted_nonneg (Q x) n) (hQ x h hy n) Y)
      refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
      · exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ih (hi i))
          (restricted_nonneg (Q x) n)
      exact mul_le_mul (Finset.sum_le_sum fun i _ => restricted_floor (offspring x i) n)
        (ih hx) (restricted_nonneg _ _) (Finset.sum_nonneg fun _ _ => base_nonneg _)
    exact ((surviving_le_hit Q L _ x).trans (hit_antitone hY hy.le)).trans
      (le_add_of_nonneg_left (barrier_nonneg hL hx))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
