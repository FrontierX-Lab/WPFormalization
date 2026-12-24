import Papers.WP.Proof.Spectral.Huang.AllCusps.PositiveNodeExtrapolation
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

open Set Polynomial Finset

namespace WP.V5.Spectral.ZeroCuspTransfer

/-- Values at the first positive integer nodes bound any nonnegative
integer evaluation of the same degree-d polynomial, with the exact
growth exponent d in the cusp count. -/
theorem polynomial_bound_from_positive_nodes_at (p : Polynomial ℝ) (d n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hxn : x ≤ n)
    (hdeg : p.natDegree ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (hNodes : ∀ k ∈ Finset.Icc 1 (d + 1), |p.eval (k : ℝ)| ≤ B) :
    |p.eval x| ≤ (n + 1 : ℝ)^d * (d + 1 : ℝ)^(d + 1) * B := by
  let nodes : Fin (d + 1) → ℝ := fun i => (i.val : ℝ) + 1
  have hInj : InjOn nodes ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) := by
    intro i _ j _ hij
    apply Fin.ext
    have hi : (i.val : ℝ) = (j.val : ℝ) := by dsimp [nodes] at hij; linarith
    exact_mod_cast hi
  have hDegree : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    have hd : p.natDegree < d + 1 := Nat.lt_succ_of_le hdeg
    have hw : (p.natDegree : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr hd
    simpa only [Finset.card_univ, Fintype.card_fin] using degree_le_natDegree.trans_lt hw
  let W : ℝ := (n + 1 : ℝ) * (d + 1 : ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hEach (i j : Fin (d + 1)) (hj : j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i) :
      |(Lagrange.basisDivisor (nodes i) (nodes j)).eval x| ≤ W := by
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hDen : (1 : ℝ) ≤ |nodes i - nodes j| := by
      simpa only [nodes, add_sub_add_right_eq_sub] using nat_cast_sub_abs_ge_one i.val j.val hne
    have hRecip : |nodes i - nodes j|⁻¹ ≤ 1 :=
      (inv_le_one₀ (zero_lt_one.trans_le hDen)).2 hDen
    have hVal (j : Fin (d + 1)) : 0 ≤ nodes j ∧ nodes j ≤ (d + 1 : ℝ) := by
      have hjd : (j.val : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      dsimp [nodes]
      exact ⟨by positivity, by linarith⟩
    have hNumerator : |x - nodes j| ≤ W := by
      calc
        _ ≤ |x| + |nodes j| := abs_sub _ _
        _ ≤ (n : ℝ) + (d + 1 : ℝ) := by
          rw [abs_of_nonneg hx, abs_of_nonneg (hVal j).1]
          exact add_le_add hxn (hVal j).2
        _ ≤ W := by
          dsimp [W]
          nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (Nat.cast_nonneg d)]
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, abs_mul, abs_inv]
    exact (mul_le_mul hRecip hNumerator (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBasis (i : Fin (d + 1)) : |(Lagrange.basis univ nodes i).eval x| ≤ W ^ d := by
    simp only [Lagrange.basis, eval_prod, abs_prod]
    calc
      _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i, W :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (hEach i)
      _ = _ := by simp
  have hInterp := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hInj hDegree)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hInterp
  rw [hInterp]
  calc
    _ ≤ ∑ i : Fin (d + 1), |p.eval (nodes i) * (Lagrange.basis univ nodes i).eval x| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (d + 1), B * W ^ d := by
      apply sum_le_sum
      intro i _
      have hi : i.val + 1 ∈ Finset.Icc 1 (d + 1) :=
        mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt i.isLt⟩
      have hv : |p.eval (nodes i)| ≤ B := by
        simpa only [nodes, Nat.cast_add, Nat.cast_one] using hNodes (i.val + 1) hi
      rw [abs_mul]
      exact mul_le_mul hv (hBasis i) (abs_nonneg _) hB
    _ = (n + 1 : ℝ)^d * (d + 1 : ℝ)^(d + 1) * B := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, W, pow_succ, mul_pow]
      push_cast
      ring

/-- Values at the first positive integer nodes bound any nonnegative
integer evaluation of the same degree-d polynomial, with the exact
growth exponent d in the cusp count. -/
theorem polynomial_bound_from_positive_nodes (p : Polynomial ℝ) (d n : ℕ)
    (hdeg : p.natDegree ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (hNodes : ∀ k ∈ Finset.Icc 1 (d + 1), |p.eval (k : ℝ)| ≤ B) :
    |p.eval (n : ℝ)| ≤ (n + 1 : ℝ)^d * (d + 1 : ℝ)^(d + 1) * B := by
  exact polynomial_bound_from_positive_nodes_at p d n n (Nat.cast_nonneg _) le_rfl hdeg B hB hNodes

end WP.V5.Spectral.ZeroCuspTransfer
