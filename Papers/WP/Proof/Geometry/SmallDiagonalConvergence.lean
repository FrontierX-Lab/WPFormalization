import Papers.WP.Proof.Geometry.QuadraticContraction

noncomputable section
open scoped MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

private theorem abs_diagonal_factor_bound (a x D U M : ℝ)
    (ha : |a| ≤ U) (hx : |x| ≤ M) :
    |a + x * D| * |D| ≤ U * |D| + M * D ^ 2 := by
  calc
    |a + x * D| * |D| ≤ (|a| + |x| * |D|) * |D| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg D)
      simpa only [abs_mul] using abs_add_le a (x * D)
    _ ≤ (U + M * |D|) * |D| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg D)
      exact add_le_add ha (mul_le_mul_of_nonneg_right hx (abs_nonneg D))
    _ = U * |D| + M * D ^ 2 := by
      rw [add_mul, mul_assoc, ← sq, sq_abs]

/-- Both off-diagonal entries converge to zero, and the diagonal entries
converge to the fixed actual diagonal matrix. The two explicit rational
contraction inequalities will later be derived from geometric displacement. -/
theorem conjugateIterate_tendsto_of_small (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hq : (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1)
    (hr : max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1) :
    Tendsto (conjugateIterate A B) atTop (𝓝 A) := by
  let C := conjugateIterate A B
  let x (n : ℕ) := C n 0 1 * C n 1 0
  let D := A 0 0 - A 1 1
  let M := |x 0|
  let q := D ^ 2 * (1 + M)
  let r := max |A 0 0| |A 1 1| * |D| + M * D ^ 2
  have hq' : q < 1 := hq
  have hr' : r < 1 := hr
  have hq0 : 0 ≤ q := by dsimp [q, M]; positivity
  have hr0 : 0 ≤ r := by dsimp [r, M]; positivity
  have hstep (n : ℕ) : |x (n + 1)| ≤ D ^ 2 * (1 + |x n|) * |x n| := by
    have he := conjugate_diagonal_offdiag_product A (C n) hb hc
    change x (n + 1) = -(1 + x n) * x n * D^2 at he
    rw [he]
    simp only [abs_neg, abs_mul, abs_pow, sq_abs]
    calc
      |1 + x n| * |x n| * D ^ 2 ≤ (1 + |x n|) * |x n| * D ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [abs_one] using abs_add_le 1 (x n)
      _ = _ := by ring
  have hx : Tendsto x atTop (𝓝 0) :=
    quadratic_tendsto_zero x (D^2) (sq_nonneg _) hstep hq'
  have hbound (n : ℕ) : |x n| ≤ M := by
    have h := quadratic_geometric_bound x (D^2) (sq_nonneg _) hstep hq'.le n
    exact h.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq0 hq'.le))
  have h00 (n : ℕ) : C (n + 1) 0 0 = A 0 0 + x n * D :=
    (conjugate_diagonal_entries A (C n) hb hc).1
  have h11 (n : ℕ) : C (n + 1) 1 1 = A 1 1 + (-x n) * D := by
    have h := (conjugate_diagonal_entries A (C n) hb hc).2.2.2
    change C (n + 1) 1 1 = A 1 1 - x n * D at h
    rw [h]
    ring
  have ht00 : Tendsto (fun n => C n 0 0) atTop (𝓝 (A 0 0)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h : Tendsto (fun n => A 0 0 + x n * D) atTop (𝓝 (A 0 0)) := by
      simpa using tendsto_const_nhds.add (hx.mul_const D)
    exact h.congr' (Eventually.of_forall (fun n => (h00 n).symm))
  have ht11 : Tendsto (fun n => C n 1 1) atTop (𝓝 (A 1 1)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h : Tendsto (fun n => A 1 1 + (-x n) * D) atTop (𝓝 (A 1 1)) := by
      simpa using tendsto_const_nhds.add (hx.neg.mul_const D)
    exact h.congr' (Eventually.of_forall (fun n => (h11 n).symm))
  have hbcoef (n : ℕ) : |C (n + 1) 0 0 * D| ≤ r := by
    rw [abs_mul, h00]
    exact abs_diagonal_factor_bound _ _ _ _ _ (le_max_left _ _) (hbound n)
  have hccoef (n : ℕ) : |C (n + 1) 1 1 * D| ≤ r := by
    rw [abs_mul, h11]
    exact abs_diagonal_factor_bound _ _ _ _ _ (le_max_right _ _)
      (by simpa only [abs_neg] using hbound n)
  have ht01 : Tendsto (fun n => C n 0 1) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply linear_contraction_tendsto_zero _ r hr0 hr'
    intro n
    have he := (conjugate_diagonal_entries A (C (n+1)) hb hc).2.1
    change C (n+1+1) 0 1 = -C (n+1) 0 0 * C (n+1) 0 1 * D at he
    rw [he]
    calc
      |-C (n+1) 0 0 * C (n+1) 0 1 * D| =
          |C (n+1) 0 0 * D| * |C (n+1) 0 1| := by simp only [abs_mul, abs_neg]; ring
      _ ≤ r * |C (n+1) 0 1| := mul_le_mul_of_nonneg_right (hbcoef n) (abs_nonneg _)
  have ht10 : Tendsto (fun n => C n 1 0) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply linear_contraction_tendsto_zero _ r hr0 hr'
    intro n
    have he := (conjugate_diagonal_entries A (C (n+1)) hb hc).2.2.1
    change C (n+1+1) 1 0 = C (n+1) 1 0 * C (n+1) 1 1 * D at he
    rw [he]
    calc
      |C (n+1) 1 0 * C (n+1) 1 1 * D| =
          |C (n+1) 1 1 * D| * |C (n+1) 1 0| := by simp only [abs_mul]; ring
      _ ≤ r * |C (n+1) 1 0| := mul_le_mul_of_nonneg_right (hccoef n) (abs_nonneg _)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact ht00
  · change Tendsto (fun n => C n 0 1) atTop (𝓝 (A 0 1))
    rw [hb]
    exact ht01
  · change Tendsto (fun n => C n 1 0) atTop (𝓝 (A 1 0))
    rw [hc]
    exact ht10
  · exact ht11

end WP.Geometry.HyperbolicMargulis
