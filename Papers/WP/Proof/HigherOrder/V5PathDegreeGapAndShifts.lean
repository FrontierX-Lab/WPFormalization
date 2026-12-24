import Papers.WP.Proof.HigherOrder.V5AllocatedPathShiftBounds
import Papers.WP.Proof.HigherOrder.V5KernelShiftMetadata

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma source_path_degree_gap (M p j k : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (hkj : k < j)
    (a D : ℝ) (ha : 0 < a) (hD : 0 ≤ D) :
    (D+p+1)*Real.exp (-a*((j-k:ℕ):ℝ)*D/j) ≤
      p+1+(j:ℝ)/(Real.exp 1*a*((j-k:ℕ):ℝ)) ∧
    p+1+(j:ℝ)/(Real.exp 1*a*((j-k:ℕ):ℝ)) ≤ 3*pathWeight M p j a := by
  have hjR : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hr : (1:ℝ) ≤ (j-k:ℕ) := by exact_mod_cast (show 1≤j-k by omega)
  have hα : 0 < a*((j-k:ℕ):ℝ)/j := by positivity
  have hg := linear_degree_exponential_gap hα hD (Nat.cast_nonneg (α := ℝ) p)
  have he : Real.exp (-1)/(a*((j-k:ℕ):ℝ)/j) = (j:ℝ)/(Real.exp 1*a*((j-k:ℕ):ℝ)) := by
    rw [Real.exp_neg]
    field_simp
  rw [he] at hg
  have he' : -(a*((j-k:ℕ):ℝ)/j)*D = -a*((j-k:ℕ):ℝ)*D/j := by ring
  rw [he'] at hg
  refine ⟨hg,?_⟩
  have hE : 1 ≤ Real.exp (1:ℝ) := Real.one_le_exp (by norm_num)
  have hprod : 1 ≤ Real.exp 1*((j-k:ℕ):ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hr)]
  have hden : a ≤ Real.exp 1*a*((j-k:ℕ):ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hprod ha.le
    nlinarith
  have hfrac : (j:ℝ)/(Real.exp 1*a*((j-k:ℕ):ℝ)) ≤ (j:ℝ)/a :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha hden
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hMR : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hMj := mul_le_mul_of_nonneg_right hMR (show (0:ℝ) ≤ (j:ℝ)/a by positivity)
  dsimp only [pathWeight]
  have hscale : (M:ℝ)*((j:ℝ)/a) = (M:ℝ)*j/a := by ring
  rw [hscale] at hMj
  nlinarith [show (0:ℝ) ≤ (j:ℝ)/a by positivity]

lemma source_rational_shift_path_bound (factors : List (ℝ × ℕ)) (j r i k q : ℕ)
    (horder : r+i+k+q = j) (hExp : shiftExponent factors ≤ r+i+k)
    (hc : ∀ ca ∈ factors, |ca.1| ≤ (r:ℝ)) :
    |PowerSeries.coeff q (rationalShiftProduct factors)| ≤
      ((j*r:ℕ):ℝ)^q/(q.factorial:ℝ) := by
  have hb := rational_shift_product_coeff_bound factors (r:ℝ) (Nat.cast_nonneg _) hc q
  change |PowerSeries.coeff q (rationalShiftProduct factors)| ≤
    (((shiftExponent factors+q:ℕ):ℝ)*(r:ℝ))^q/(q.factorial:ℝ) at hb
  apply hb.trans
  rw [Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have he : ((shiftExponent factors+q:ℕ):ℝ) ≤ j := by exact_mod_cast (show shiftExponent factors+q ≤ j by omega)
  exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)

lemma source_path_shift_factorial_budget (M p j r q : ℕ) (hM : 2 ≤ M) (a : ℝ) (ha : 0 < a) :
    ((j*r:ℕ):ℝ)^q/(q.factorial:ℝ) ≤
      (a/(M:ℝ))^q*pathWeight M p j a^q*Real.exp (r:ℝ) := by
  have hMp : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have hj : (j:ℝ) ≤ (a/(M:ℝ))*pathWeight M p j a := by
    unfold pathWeight
    have he : (a/(M:ℝ))*((p:ℝ)+(M:ℝ)*j/a) = a*(p:ℝ)/(M:ℝ)+j := by field_simp
    rw [he]
    linarith [div_nonneg (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) p)) hMp.le]
  have hZ : 0 ≤ pathWeight M p j a := by unfold pathWeight;positivity
  rw [Nat.cast_mul]
  calc
    _ ≤ (((a/(M:ℝ))*pathWeight M p j a)*(r:ℝ))^q/(q.factorial:ℝ) := by gcongr
    _ = (a/(M:ℝ))^q*pathWeight M p j a^q*((r:ℝ)^q/(q.factorial:ℝ)) := by rw [mul_pow,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (r:ℝ) (Nat.cast_nonneg _) q) (by positivity)

lemma source_path_child_weight_bound (M p pchild r v j : ℕ) (a : ℝ)
    (ha : 0 < a) (haM : a ≤ M) (hpp : pchild ≤ p+r) (hrv : r+v ≤ j) :
    pathWeight M pchild v a^v ≤ pathWeight M p j a^v := by
  have he := shifted_marking_order_scale_le (M := (M:ℝ)) ha haM hpp hrv
  apply pow_le_pow_left₀ _ he
  change 0 ≤ (pchild:ℝ)+(M:ℝ)*v/a
  positivity

end WP.HigherOrder.V5
