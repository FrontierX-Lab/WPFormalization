import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselTruncation

/-! Uniform finite bounds for the first moment of the renewal kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem pi_sq : Real.pi ^ 2 ≤ 9.87 := by
  nlinarith [Real.pi_lt_d4, Real.pi_pos]

theorem b_three {r : ℕ} (hr : 3 ≤ r) : b r ≤ 0.1 := by
  have h : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [b, div_le_iff₀ (by positivity)]
  nlinarith [pi_sq]

theorem b_two : b 2 ≤ 0.157 := by
  norm_num [b]
  linarith [pi_sq]

theorem psum_step (r n : ℕ) {x y u v t : ℝ}
    (hx : psum (P r) n ≤ x) (hy : psum (wt (P r)) n ≤ y)
    (hu : psum (P (r + 1)) n ≤ u) (hv : psum (wt (P (r + 1))) n ≤ v)
    (ht : b r ≤ t) :
    psum (P r) (n + 1) ≤ t * (x * u) + 1 ∧
      psum (wt (P r)) (n + 1) ≤ t * (y * u + x * v) + 1 := by
  have hx' := (psum_nonneg (P_nonneg r) n).trans hx
  have hy' := (psum_nonneg (wt_nonneg (P_nonneg r)) n).trans hy
  have hu' := (psum_nonneg (P_nonneg _) n).trans hu
  have hv' := (psum_nonneg (wt_nonneg (P_nonneg _)) n).trans hv
  have hm : psum (P r * P (r + 1)) n ≤ x * u :=
    (psum_mul (P_nonneg _) (P_nonneg _) n).trans
      (mul_le_mul hx hu (psum_nonneg (P_nonneg _) _) hx')
  have hn : psum (wt (P r) * P (r + 1)) n ≤ y * u :=
    (psum_mul (wt_nonneg (P_nonneg _)) (P_nonneg _) n).trans
      (mul_le_mul hy hu (psum_nonneg (P_nonneg _) _) hy')
  have ho : psum (P r * wt (P (r + 1))) n ≤ x * v :=
    (psum_mul (P_nonneg _) (wt_nonneg (P_nonneg _)) n).trans
      (mul_le_mul hx hv (psum_nonneg (wt_nonneg (P_nonneg _)) _) hx')
  rw [psum_P, psum_wt_P]
  constructor
  · exact add_le_add ((mul_le_mul_of_nonneg_left hm (b_pos r).le).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))) le_rfl
  exact add_le_add ((mul_le_mul_of_nonneg_left (add_le_add hn ho) (b_pos r).le).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) le_rfl

theorem psum_three {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    psum (P r) n ≤ 1.13 ∧ psum (wt (P r)) n ≤ 1.3 := by
  induction n generalizing r with
  | zero => norm_num [psum, cf_wt, P_zero]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih hr
    obtain ⟨hu,hv⟩ := ih (r := r + 1) (by omega)
    have he := psum_step r n hx hy hu hv (b_three hr)
    exact ⟨he.1.trans (by norm_num), he.2.trans (by norm_num)⟩

theorem psum_two (n : ℕ) :
    psum (P 2) n ≤ 1.22 ∧ psum (wt (P 2)) n ≤ 1.53 := by
  induction n with
  | zero => norm_num [psum, cf_wt, P_zero]
  | succ n ih =>
    obtain ⟨hu,hv⟩ := psum_three (r := 3) le_rfl n
    have he := psum_step 2 n ih.1 ih.2 hu hv b_two
    exact ⟨he.1.trans (by norm_num), he.2.trans (by norm_num)⟩

theorem d_sum_bound (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * d j) ≤ 1.09 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have he (j : ℕ) :
        ((j + 1 : ℕ) : ℝ) * d (j + 1) =
          (if j = 0 then b 0 else 0) + b 1 * cf j (wt (P 2)) := by
      rw [d_succ, cf_wt, Nat.cast_add, Nat.cast_one]
      split
      · subst j
        simp
      ring
    rw [Finset.sum_range_succ']
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
    have h := mul_le_mul_of_nonneg_left (psum_two n).2 (b_pos 1).le
    refine (add_le_add le_rfl h).trans ?_
    norm_num [b]
    linarith [pi_sq]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
