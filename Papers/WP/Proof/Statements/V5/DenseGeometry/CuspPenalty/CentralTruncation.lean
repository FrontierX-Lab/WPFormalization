import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralDefinitions
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.CentralBridge
open Set Finset WP.V5.Stage1.BoundaryGraph

/-- Genuine positive Taylor sums are increasing in the physical cusp weight. -/
theorem marked_mono (P : PsiTheory) (h r : ℕ) (hr : 1 ≤ r)
    (hs : Stable h r) (x y : ℝ) (hx : x ∈ Ico 0 xCritical)
    (hy : y ∈ Ico 0 xCritical) (hxy : x ≤ y) :
    markedF P h r x ≤ markedF P h r y := by
  exact hasSum_le (fun a => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx.1 hxy a)
    (marked_generating_nonnegative_coefficients P h r hr hs a).1)
    (marked_real_hasSum P h r x hx) (marked_real_hasSum P h r y hy)

/-- The actual finite truncation, including its floor endpoint and theta=0. -/
theorem truncated_le (P : PsiTheory) (h r : ℕ) (hr : 1 ≤ r)
    (hd : 1 ≤ complexity h r) (theta : ℝ) (htheta : 0 ≤ theta)
    (x : ℝ) (hx : 0 ≤ x) (hy : x * Real.exp (-1) < xCritical) :
    truncatedMarkedF P h r theta x ≤
      Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) := by
  have hs : Stable h r := by unfold Stable complexity at *;omega
  let y := x * Real.exp (-1)
  have hy0 : 0 ≤ y := mul_nonneg hx (Real.exp_pos _).le
  have hsum := marked_real_hasSum P h r y ⟨hy0,hy⟩
  have hcoef := marked_generating_nonnegative_coefficients P h r hr hs
  have hfinite : (∑ a ∈ range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
      realCoeff (iteratedDeriv r (Phi P h)) a * y^a) ≤ markedF P h r y := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun a _ => mul_nonneg (hcoef a).1 (pow_nonneg hy0 a))
  have hxy : x = Real.exp 1 * y := by
    dsimp only [y]
    rw [Real.exp_neg]
    field_simp
  unfold truncatedMarkedF
  calc
    _ ≤ ∑ a ∈ range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
        Real.exp (theta * (complexity h r : ℝ)) *
          (realCoeff (iteratedDeriv r (Phi P h)) a * y^a) := by
      apply sum_le_sum
      intro a ha
      have ha' : (a : ℝ) ≤ theta * (complexity h r : ℝ) :=
        (Nat.cast_le.mpr (by simpa only [Finset.mem_range,Nat.lt_add_one_iff] using ha)).trans
          (Nat.floor_le (mul_nonneg htheta (Nat.cast_nonneg _)))
      have he : x^a = Real.exp (a : ℝ) * y^a := by
        calc
          x^a = (Real.exp 1 * y)^a := by rw [←hxy]
          _ = Real.exp (a : ℝ) * y^a := by
            rw [mul_pow,←Real.exp_nat_mul]
            simp only [mul_one]
      rw [he]
      have ht := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha')
        (mul_nonneg (hcoef a).1 (pow_nonneg hy0 a))
      convert ht using 1 <;> ring
    _ = Real.exp (theta * (complexity h r : ℝ)) *
        (∑ a ∈ range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
          realCoeff (iteratedDeriv r (Phi P h)) a * y^a) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinite (Real.exp_pos _).le

end WP.V5.DenseGeometry.CentralBridge
