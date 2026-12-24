import Papers.WP.Proof.Spectral.Hecke.Poincare.WordLengthSeries

/-! Series tests for nonnegative sums over the levels of a word code. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof

theorem summable_level_of_small_block {C : ℝ} {Z : ℕ → ℝ} (hC : 0 ≤ C)
    (hZ : ∀ j, 0 ≤ Z j) (hAppend : ∀ j k, Z (j+k) ≤ C*(Z j * Z k))
    {n : ℕ} (hn : 0 < n) (hSmall : C * Z n < 1) : Summable Z := by
  have hIter (m r : ℕ) : Z (m*n+r) ≤ (C*Z n)^m * Z r := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIdx : (m+1)*n+r = (m*n+r)+n := by rw [Nat.succ_mul]; omega
      rw [hIdx]
      calc
        _ ≤ C*(Z (m*n+r)*Z n) := hAppend _ _
        _ = (C*Z n)*Z (m*n+r) := by ring
        _ ≤ (C*Z n)*((C*Z n)^m*Z r) := mul_le_mul_of_nonneg_left ih (mul_nonneg hC (hZ _))
        _ = (C*Z n)^(m+1)*Z r := by rw [pow_succ']; ring
  have hGeom : Summable (fun m : ℕ => (C*Z n)^m) :=
    summable_geometric_of_lt_one (mul_nonneg hC (hZ n)) hSmall
  let : NeZero n := NeZero.of_pos hn
  let e := (Nat.divModEquiv n).symm
  rw [← e.summable_iff]
  have hP : Summable (fun p : ℕ × Fin n => (C*Z n)^p.1 * Z p.2.val) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (pow_nonneg (mul_nonneg hC (hZ n)) _) (hZ _))).2
      ⟨fun _ => Summable.of_finite,?_⟩
    change Summable (fun m : ℕ => ∑' j : Fin n, (C*Z n)^m * Z j.val)
    simp only [tsum_mul_left]
    exact hGeom.mul_right _
  exact hP.of_nonneg_of_le (fun p => hZ (e p)) (fun p => hIter p.1 p.2.val)

theorem nonsummable_level_of_large_block {Z : ℕ → ℝ} (hZ₀ : 0 < Z 0)
    (hAppend : ∀ j k, Z j * Z k ≤ Z (j+k))
    {n : ℕ} (hn : 0 < n) (hLarge : 1 < Z n) : ¬ Summable Z := by
  intro h
  have hi : Function.Injective (fun m : ℕ => m*n) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hn hab
  have hIter (m : ℕ) : Z 0 ≤ Z (m*n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul]
      have h₁ : Z 0 ≤ Z (m*n)*Z n := by
        have h₂ : 0 ≤ Z (m*n) := (hZ₀.trans_le ih).le
        calc
          _ ≤ Z (m*n) := ih
          _ ≤ Z (m*n)*Z n := le_mul_of_one_le_right h₂ hLarge.le
      exact h₁.trans (hAppend _ _)
  have hLim := (h.comp_injective hi).tendsto_atTop_zero
  have hZero : Z 0 ≤ 0 := ge_of_tendsto hLim (Eventually.of_forall hIter)
  exact hZ₀.not_ge hZero

#print axioms summable_level_of_small_block
#print axioms nonsummable_level_of_large_block

end WP.V5.Spectral.HeckePoincareProof
