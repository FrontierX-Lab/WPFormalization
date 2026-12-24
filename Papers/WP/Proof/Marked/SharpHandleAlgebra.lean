import Papers.WP.Proof.HigherOrder.ZeroConstantProductRemainder

/-! The exact first-loss shift and the zero-constant product retain separate
coefficient bounds at each lower order. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

def sharpLossOneCoefficientBudget (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), e j/((n-j).factorial:ℝ)

lemma sharpLossOneCoefficientBudget_nonneg (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (n : ℕ) :
    0 ≤ sharpLossOneCoefficientBudget e n := sum_nonneg fun j _ => div_nonneg (he j) (by positivity)

/-- Translating a loss-one prefix convolves its coefficient budgets with
reciprocal factorials, without a geometric loss at the highest index. -/
theorem sharp_loss_one_prefix_coefficient (f : Series) (n : ℕ) (S : ℝ)
    (e : ℕ → ℝ) (hS : (n : ℝ) ≤ S) (_he : ∀ j, 0 ≤ e j)
    (hf : ∀ j ≤ n, |PowerSeries.coeff j f| ≤ e j * S^j) :
    |PowerSeries.coeff (n+1) (complexityShift 1 (PowerSeries.X*f))| ≤
      sharpLossOneCoefficientBudget e n*S^n := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg n).trans hS
  rw [complexityShift_one_X_coeff]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold sharpLossOneCoefficientBudget
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ n := by have := mem_range.mp hj; omega
  have hBin : (Nat.choose n j:ℝ) ≤ S^(n-j)/((n-j).factorial:ℝ) := by
    rw [← Nat.choose_symm hj']
    exact (Nat.choose_le_pow_div (n-j) n).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hS _) (by positivity))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul hBin (hf j hj') (abs_nonneg _) (by positivity)).trans_eq
  have hp : S^(n-j)*S^j=S^n := by rw [← pow_add,Nat.sub_add_cancel hj']
  calc
    _ = (e j/((n-j).factorial:ℝ))*(S^(n-j)*S^j) := by ring
    _ = _ := by rw [hp]

/-- The zero constant removes the need for an order-L remainder of the
second factor. The prefix coefficients enter at their original indices. -/
theorem sharp_zero_constant_product_remainder (x y : ℝ) (f g : Series) (L : ℕ)
    (hL : 2 ≤ L) (S h R Y₀ : ℝ) (e H : ℕ → ℝ) (hS : 0 ≤ S) (hh : 0 < h)
    (hR : 0 ≤ R) (hY₀ : 0 ≤ Y₀) (he : ∀ j, 0 ≤ e j) (hH : ∀ j, 0 ≤ H j)
    (hf₀ : PowerSeries.coeff 0 f=0) (hy : |y| ≤ Y₀)
    (hx : |x-truncationValue f L (1/h)| ≤ R*S^(L-1)/h^L)
    (hf : ∀ i < L-1, |PowerSeries.coeff (i+1) f| ≤ e i*S^i)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ L-1→
      |y-truncationValue g j (1/h)| ≤ H j*S^j/h^j) :
    |x*y-truncationValue (f*g) L (1/h)| ≤
      S^(L-1)/h^L*(Y₀*R+∑ i ∈ range (L-1), e i*H (L-1-i)) := by
  have hn := zero_constant_left_product_remainder_norm_le x y (1/h) f g L (by omega) hf₀
  have hfirst : |x-truncationValue f L (1/h)| * |y| ≤ (S^(L-1)/h^L)*(Y₀*R) := by
    convert mul_le_mul hx hy (abs_nonneg y) (by positivity : 0 ≤ R*S^(L-1)/h^L) using 1
    ring
  have hterm (i : ℕ) (hi : i ∈ range (L-1)) :
      |PowerSeries.coeff (i+1) f| * |1/h|^(i+1)*|y-truncationValue g (L-(i+1)) (1/h)| ≤
        (S^(L-1)/h^L)*(e i*H (L-1-i)) := by
    have hiL : i < L-1 := mem_range.mp hi
    have hj : L-(i+1)=L-1-i := by omega
    have hcoef : |PowerSeries.coeff (i+1) f| * |1/h|^(i+1) ≤ e i*S^i/h^(i+1) := by
      rw [abs_of_pos (one_div_pos.mpr hh)]
      convert mul_le_mul_of_nonneg_right (hf i hiL) (pow_nonneg (one_div_pos.mpr hh).le (i+1))
        using 1
      rw [div_pow,one_pow]
      ring
    rw [hj]
    have hp := hg (L-1-i) (by omega) (by omega)
    apply (mul_le_mul hcoef hp (abs_nonneg _) (div_nonneg (mul_nonneg (he i) (pow_nonneg hS _)) (pow_nonneg hh.le _))).trans_eq
    have hSp : S^i*S^(L-1-i)=S^(L-1) := by rw [← pow_add,Nat.add_sub_of_le hiL.le]
    have hhp : h^(i+1)*h^(L-1-i)=h^L := by rw [← pow_add]; congr 1; omega
    calc
      _ = e i*H (L-1-i)*(S^i*S^(L-1-i))/(h^(i+1)*h^(L-1-i)) := by ring
      _ = _ := by rw [hSp,hhp]; ring
  exact hn.trans ((add_le_add hfirst (sum_le_sum hterm)).trans_eq (by rw [← mul_sum]; ring))

end WP.HigherOrder
