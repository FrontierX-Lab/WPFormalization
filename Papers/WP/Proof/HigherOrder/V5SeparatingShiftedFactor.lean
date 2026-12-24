import Papers.WP.Proof.HigherOrder.V5SeparatingJointPrefix
import Papers.WP.Proof.HigherOrder.V5LossShiftCoefficients
import Papers.WP.Proof.HigherOrder.V5FiniteProductRemainder

/-! One actual shifted cusp factor is estimated from its individual strict
lower-order error. The true inverse denominator is bounded in a linear
window. No product/ratio/separating error is assumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma known_loss_shifted_scale_le (M Mc A a : ℝ) (p p' r q L : ℕ)
    (hMc : 0 ≤ Mc) (ha : 0 < a) (haA : a ≤ A) (haM : a ≤ M)
    (hMcM : Mc * A ≤ M) (hpp : p' ≤ p + r) (hrq : r + q ≤ L) :
    (p' : ℝ) + Mc * q ≤ exponentialOrderScale M a p L := by
  have hMa : Mc * a ≤ M := (mul_le_mul_of_nonneg_left haA hMc).trans hMcM
  have hm : Mc * q ≤ M * q / a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [mul_le_mul_of_nonneg_right hMa (Nat.cast_nonneg q)]
  have hs : (p' : ℝ) + Mc * q ≤ exponentialOrderScale M a p' q := by
    unfold exponentialOrderScale
    linarith
  exact hs.trans (shifted_marking_order_scale_le ha haM hpp hrq)

lemma inverse_linear_actual_abs_le_two (c r h : ℝ) (_hr : 0 ≤ r) (hc : |c| ≤ r)
    (hh : 0 < h) (hrh : 2 * r ≤ h) : |(1 - c / h)⁻¹| ≤ 2 := by
  have hcx : c / h ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by linarith [le_abs_self c])
  have hd : 1 / 2 ≤ 1 - c / h := by linarith
  have hd0 : 0 < 1 - c / h := by linarith
  rw [abs_inv, abs_of_pos hd0]
  simpa only [one_div] using (one_div_le hd0 (by norm_num : (0 : ℝ) < 2)).mpr hd

lemma shifted_cusp_inverse_single_weight_remainder
    (x E C B : ℝ) (f : Series) (q L : ℕ) (hq : 1 ≤ q) (hqL : q + 1 ≤ L)
    (c r S h : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S)
    (hh : 0 < h) (hrh : 2 * r ≤ h) (hLh : (L : ℝ) / h ≤ 1)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ C * B ^ i * S ^ i)
    (hx : |x - truncationValue f q (1 / (h - c))| ≤ E * S ^ q / (h - c) ^ q) :
    |x / (1 - c / h) - truncationValue
        (complexityShift c f * (1 - PowerSeries.C c * PowerSeries.X)⁻¹) q (1 / h)| ≤
      (S ^ q / h ^ q) *
        (2 * Real.exp (3 * r) * (E + ∑ i ∈ Finset.range q, C * B ^ i) +
          2 * C * Real.exp (4 * r) * ∑ i ∈ Finset.range q, (2 * max B 1) ^ i) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  let B₁ := 2 * max B 1
  let eShift : ℕ → ℝ := fun i => (2 * C * Real.exp r) * B₁ ^ i
  let R := Real.exp (3 * r) * (E + ∑ i ∈ Finset.range q, C * B ^ i)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have heShift (i : ℕ) : 0 ≤ eShift i := by dsimp [eShift, B₁]; positivity
  have hknown (i : ℕ) (hi : i < q) : |PowerSeries.coeff i (complexityShift c f)| ≤ eShift i * S ^ i := by
    have hb := complexityShift_coeff_loss_weight c r S f (fun k => C * B ^ k) i L hr hc hS (by omega)
      (by intro k; positivity) (fun k hk => hf k (by omega))
    have hs := finite_geometric_budget_succ C B hC hB i
    have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ S ^ i * Real.exp r by positivity)
    exact hb.trans (ht.trans_eq (by dsimp [eShift, B₁]; ring))
  have hshift := actual_shifted_remainder_single_weight x E f (fun i => C * B ^ i) q L (by omega)
    c r S h 1 hr hc hS hh hrh hLh hE (by intro i; positivity) hf hx
  norm_num only at hshift
  have hshift' : |x - truncationValue (complexityShift c f) q (1 / h)| ≤ R * S ^ q / h ^ q := by
    exact hshift.trans_eq (by dsimp [R]; ring)
  have hinv (k : ℕ) (hk : 1 ≤ k) (hkq : k ≤ q) :
      |(1 - c / h)⁻¹ - truncationValue ((1 - PowerSeries.C c * PowerSeries.X)⁻¹) k (1 / h)| ≤
        Real.exp (3 * r) * S ^ k / h ^ k := by
    have hb := inverse_linear_power_truncation_error_single_weight 1 k L hk (by omega)
      c r S h 1 hr hc hS hh hrh hLh
    norm_num only at hb
    simpa only [one_div, pow_one] using hb
  have hb := product_remainder_single_weight_uniform x ((1 - c / h)⁻¹) (complexityShift c f)
    ((1 - PowerSeries.C c * PowerSeries.X)⁻¹) q hq S h 2 R eShift (fun _ => Real.exp (3 * r))
    hS0 hh (by norm_num) hR heShift (fun _ => (Real.exp_pos _).le)
    (inverse_linear_actual_abs_le_two c r h hr hc hh hrh) hshift' hknown hinv
  have he : Real.exp (4 * r) = Real.exp r * Real.exp (3 * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum : (∑ i ∈ Finset.range q, eShift i * Real.exp (3 * r)) =
      2 * C * Real.exp (4 * r) * ∑ i ∈ Finset.range q, B₁ ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he]
    dsimp [eShift]
    ring
  rw [hsum] at hb
  exact hb.trans_eq (by dsimp [R, B₁]; rw [div_eq_mul_inv]; ring)

lemma shifted_cusp_inverse_geometric_remainder
    (x E C B : ℝ) (f : Series) (q L : ℕ) (hq : 1 ≤ q) (hqL : q + 1 ≤ L)
    (c r S h : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S)
    (hh : 0 < h) (hrh : 2 * r ≤ h) (hLh : (L : ℝ) / h ≤ 1)
    (hE : 0 ≤ E) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ C * B ^ i * S ^ i)
    (hx : |x - truncationValue f q (1 / (h - c))| ≤ E * S ^ q / (h - c) ^ q) :
    |x / (1 - c / h) - truncationValue
        (complexityShift c f * (1 - PowerSeries.C c * PowerSeries.X)⁻¹) q (1 / h)| ≤
      (2 + 4 * C) * Real.exp (4 * r) * S ^ q / h ^ q * (E + (4 * B) ^ q) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hraw := shifted_cusp_inverse_single_weight_remainder x E C B f q L hq hqL c r S h hr hc hS hh hrh hLh hE hC0 hB0 hf hx
  have hmax : max B 1 = B := max_eq_left hB
  have hsum0 : (∑ i ∈ Finset.range q, C * B ^ i) ≤ C * (4 * B) ^ q := by
    have ht := finite_geometric_budget C B hC0 hB0 q
    rw [hmax] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 2 * B ≤ 4 * B) q) hC0)
  have hsum1 : (∑ i ∈ Finset.range q, (2 * max B 1) ^ i) ≤ (4 * B) ^ q := by
    have ht := finite_geometric_budget 1 (2 * B) (by norm_num) (by positivity) q
    have htmax : max (2 * B) 1 = 2 * B := max_eq_left (by linarith)
    simpa only [hmax, htmax, one_mul, show 2 * (2 * B) = 4 * B by ring] using ht
  have he3 : Real.exp (3 * r) ≤ Real.exp (4 * r) := Real.exp_le_exp.mpr (by linarith)
  have hU : 0 ≤ (4 * B) ^ q := by positivity
  have hsum0nonneg : 0 ≤ ∑ i ∈ Finset.range q, C * B ^ i := Finset.sum_nonneg (fun i hi => by positivity)
  have hbracket :
      2 * Real.exp (3 * r) * (E + ∑ i ∈ Finset.range q, C * B ^ i) +
        2 * C * Real.exp (4 * r) * ∑ i ∈ Finset.range q, (2 * max B 1) ^ i ≤
      (2 + 4 * C) * Real.exp (4 * r) * (E + (4 * B) ^ q) := by
    calc
      _ ≤ 2 * Real.exp (4 * r) * (E + C * (4 * B) ^ q) + 2 * C * Real.exp (4 * r) * (4 * B) ^ q :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left he3 (by norm_num))
          (add_le_add (le_refl E) hsum0) (add_nonneg hE hsum0nonneg) (by positivity))
          (mul_le_mul_of_nonneg_left hsum1 (by positivity))
      _ = Real.exp (4 * r) * (2 * E + 4 * C * (4 * B) ^ q) := by ring
      _ ≤ Real.exp (4 * r) * ((2 + 4 * C) * (E + (4 * B) ^ q)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        nlinarith [mul_nonneg hC0 hE]
      _ = _ := by ring
  exact hraw.trans ((mul_le_mul_of_nonneg_left hbracket (show 0 ≤ S ^ q / h ^ q by positivity)).trans_eq (by ring))

#print axioms known_loss_shifted_scale_le
#print axioms inverse_linear_actual_abs_le_two
#print axioms shifted_cusp_inverse_single_weight_remainder
#print axioms shifted_cusp_inverse_geometric_remainder
end WP.HigherOrder.V5
