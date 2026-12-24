import Papers.WP.Proof.HigherOrder.ShiftCoefficientBounds
import Papers.WP.Proof.HigherOrder.SmallComponentCounts
import Papers.WP.Proof.HigherOrder.OrderWeights

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

def actualRationalShiftProduct (factors : List (ℝ × ℕ)) : Series :=
  (factors.map (fun ca => ((1-PowerSeries.C ca.1*PowerSeries.X)⁻¹)^ca.2)).prod

def actualShiftExponent (factors : List (ℝ × ℕ)) : ℕ := (factors.map Prod.snd).sum

lemma rational_shift_abs_domination (factors : List (ℝ × ℕ)) (c0 : ℝ)
    (hc : ∀ ca ∈ factors, |ca.1| ≤ c0) (q : ℕ) :
    |PowerSeries.coeff q (actualRationalShiftProduct factors)| ≤
      PowerSeries.coeff q (((1-PowerSeries.C c0*PowerSeries.X : Series)⁻¹)^(actualShiftExponent factors)) := by
  induction factors generalizing q with
  | nil =>
      simp only [actualRationalShiftProduct,actualShiftExponent,List.map_nil,List.prod_nil,List.sum_nil,pow_zero,coeff_one]
      split_ifs <;> norm_num
  | cons ca tail ih =>
      change |PowerSeries.coeff q (((1-PowerSeries.C ca.1*PowerSeries.X)⁻¹)^ca.2 * actualRationalShiftProduct tail)| ≤
        PowerSeries.coeff q (((1-PowerSeries.C c0*PowerSeries.X : Series)⁻¹)^(ca.2+actualShiftExponent tail))
      rw [pow_add]
      apply abs_coeff_mul_le
      · intro n
        exact inverse_linear_pow_abs_coeff_le ca.1 c0 ca.2 n (hc ca (List.mem_cons_self))
      · intro n
        exact ih (fun cb hb => hc cb (List.mem_cons_of_mem ca hb)) n

lemma rational_shift_product_coeff_bound (factors : List (ℝ × ℕ)) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hc : ∀ ca ∈ factors, |ca.1| ≤ c0) (q : ℕ) :
    |PowerSeries.coeff q (actualRationalShiftProduct factors)| ≤
      (((actualShiftExponent factors+q : ℕ) : ℝ)*c0)^q/(q.factorial : ℝ) := by
  have hd := rational_shift_abs_domination factors c0 hc q
  by_cases ha : actualShiftExponent factors = 0
  · by_cases hq : q = 0
    · subst q
      simpa only [ha,pow_zero,coeff_one,ite_true,Nat.factorial_zero,Nat.cast_one,div_one] using hd
    · have hz : PowerSeries.coeff q (((1-PowerSeries.C c0*PowerSeries.X : Series)⁻¹)^actualShiftExponent factors) = 0 := by
        simp only [ha,pow_zero,coeff_one,ite_eq_right hq]
      exact (hd.trans_eq hz).trans (by positivity)
  · have ha' : 1 ≤ actualShiftExponent factors := by omega
    have hnon : 0 ≤ PowerSeries.coeff q (((1-PowerSeries.C c0*PowerSeries.X : Series)⁻¹)^actualShiftExponent factors) := by
      rw [inverse_linear_pow_coeff _ _ _ ha']
      positivity
    exact hd.trans ((abs_of_nonneg hnon).symm.le.trans
      (inverse_linear_pow_coeff_bound c0 c0 _ q ha' (by rw [abs_of_nonneg hc0])))

lemma rational_shift_product_normalized (factors : List (ℝ × ℕ)) (j r i q : ℕ)
    (hj : 1 ≤ j) (horder : r+i+q = j) (he : actualShiftExponent factors ≤ r+i)
    (hc : ∀ ca ∈ factors, |ca.1| ≤ (max 1 r : ℕ)) (S : ℝ) (hS : (j : ℝ) ≤ S) :
    |PowerSeries.coeff q (actualRationalShiftProduct factors)| ≤ S^(2*q)/(q.factorial : ℝ) := by
  have hmax : (max 1 r : ℕ) ≤ j := max_le hj (by omega)
  have hb := rational_shift_product_coeff_bound factors (j : ℝ) (Nat.cast_nonneg _)
    (fun ca hca => (hc ca hca).trans (by exact_mod_cast hmax)) q
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hA : ((actualShiftExponent factors+q : ℕ) : ℝ) ≤ S :=
    (show ((actualShiftExponent factors+q : ℕ) : ℝ) ≤ (j : ℝ) by exact_mod_cast (show actualShiftExponent factors+q ≤ j by omega)).trans hS
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have hprod : ((actualShiftExponent factors+q : ℕ) : ℝ)*(j : ℝ) ≤ S^2 := by
    simpa only [pow_two] using mul_le_mul hA hS (Nat.cast_nonneg j) hS0
  exact (pow_le_pow_left₀ (by positivity) hprod q).trans_eq (by rw [pow_mul])

lemma scalar_gamma_factorial_count (p r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    (p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ≤ ((p+r : ℕ) : ℝ)^r := by
  have hn : p^s*(r-1).factorial ≤ (p+r)^r*s.factorial := by
    by_cases hsr : s ≤ r-1
    · have heq : (r-1).factorial = s.factorial*(s+1).ascFactorial (r-1-s) := by
        rw [Nat.factorial_mul_ascFactorial]
        congr 1
        omega
      have hasc : (s+1).ascFactorial (r-1-s) ≤ r^(r-1-s) :=
        (Nat.ascFactorial_le_pow_add s (r-1-s)).trans (Nat.pow_le_pow_left (by omega) _)
      calc
        _ = s.factorial*(p^s*(s+1).ascFactorial (r-1-s)) := by rw [heq]; ring
        _ ≤ s.factorial*((p+r)^s*(p+r)^(r-1-s)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (hasc.trans (Nat.pow_le_pow_left (by omega) _)))
        _ = s.factorial*(p+r)^(r-1) := by rw [←pow_add,show s+(r-1-s) = r-1 by omega]
        _ ≤ s.factorial*(p+r)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ = _ := Nat.mul_comm _ _
    · have he : s = r := by omega
      subst s
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.factorial_le (by omega))
  have hΓ : Real.Gamma (r : ℝ) = ((r-1).factorial : ℝ) := by
    conv_lhs => rw [show r = r-1+1 by omega,Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < s.factorial)).mpr
  rw [hΓ]
  exact_mod_cast hn

end WP.HigherOrder.V5
