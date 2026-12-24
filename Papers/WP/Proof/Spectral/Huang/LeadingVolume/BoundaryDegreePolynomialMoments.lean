import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! Polynomial moments for the actual boundary weights. The total exponential
weight is exactly the one for the sum of the physical lengths. -/

noncomputable section
namespace WP
open Finset

private lemma boundaryDegreeWeight_exp_tilt (n : ℕ) (L : Fin n → ℝ)
    (t : ℝ) (d : Fin n → ℕ) :
    Real.exp (t * (∑ i, (d i : ℝ))) * boundaryDegreeWeight n L d =
      boundaryDegreeWeight n (fun i => Real.exp (t / 2) * L i) d := by
  unfold boundaryDegreeWeight
  rw [mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show (2 : ℝ) * (d i : ℝ) * (t / 2) = t * (d i : ℝ) by ring]
  ring

/-- All degree moments of the original boundary volume weights are summable
with a dimension-independent polynomial factor in the total physical length. -/
theorem boundaryDegreeWeight_polynomial_moment (n k : ℕ) (L : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) :
    Summable (fun d : Fin n → ℕ =>
      (1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight n L d) ∧
    (∑' d : Fin n → ℕ, (1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight n L d) ≤
      Real.exp 2 * (k.factorial : ℝ) * (1 + ∑ i, L i)^k * Real.exp ((∑ i, L i) / 2) := by
  let S := ∑ i, L i
  have hS : 0 ≤ S := sum_nonneg fun i _ => hL i
  have hS1 : 0 < 1 + S := by positivity
  let t := (1 + S)⁻¹
  have ht : 0 < t := inv_pos.mpr hS1
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have htS : t * S ≤ 1 := by
    change (1 + S)⁻¹ * S ≤ 1
    rw [← div_eq_inv_mul, div_le_one hS1]
    linarith
  let c := (k.factorial : ℝ) * (1 + S)^k
  have hc : 0 ≤ c := by positivity
  let U : Fin n → ℝ := fun i => Real.exp (t / 2) * L i
  have hU : ∀ i, 0 ≤ U i := fun i => mul_nonneg (Real.exp_nonneg _) (hL i)
  have hDom (d : Fin n → ℕ) :
      (1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight n L d ≤
        (c * Real.exp t) * boundaryDegreeWeight n U d := by
    let D := 1 + ∑ i, (d i : ℝ)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hpow := Real.pow_div_factorial_le_exp (t * D) (mul_nonneg ht.le hD) k
    rw [mul_pow] at hpow
    have hFac : 0 < (k.factorial : ℝ) := by positivity
    have hn := (div_le_iff₀ hFac).mp hpow
    have htK : 0 < t^k := pow_pos ht _
    have hb := (le_div_iff₀ htK).2 (by simpa only [mul_comm] using hn : D^k * t^k ≤ _)
    have hb' : D^k ≤ c * Real.exp (t * D) := by
      refine hb.trans_eq ?_
      dsimp [t, c]
      rw [inv_pow, div_inv_eq_mul]
      ring
    calc
      _ ≤ (c * Real.exp (t * D)) * boundaryDegreeWeight n L d :=
        mul_le_mul_of_nonneg_right hb' (boundaryDegreeWeight_nonneg n L d)
      _ = _ := by
        dsimp only [D, U]
        rw [mul_add, mul_one, Real.exp_add, mul_assoc c, mul_assoc (Real.exp t),
          boundaryDegreeWeight_exp_tilt, ← mul_assoc]
  have hMajor := (boundaryDegreeWeight_summable n U).mul_left (c * Real.exp t)
  have hSum := hMajor.of_nonneg_of_le
    (fun d => mul_nonneg (by positivity) (boundaryDegreeWeight_nonneg n L d)) hDom
  refine ⟨hSum, (hSum.tsum_le_tsum hDom hMajor).trans ?_⟩
  rw [tsum_mul_left, boundaryDegreeWeight_tsum]
  refine (mul_le_mul_of_nonneg_left (boundaryFactor_zero_product_le_exp n U hU)
    (mul_nonneg hc (Real.exp_nonneg _))).trans ?_
  have hExp : Real.exp (t / 2) ≤ 1 + t := by
    have h := Real.abs_exp_sub_one_le (show |t / 2| ≤ 1 by
      rw [abs_of_nonneg (by positivity)]
      linarith)
    rw [abs_of_nonneg (show 0 ≤ t / 2 by positivity)] at h
    linarith only [le_abs_self (Real.exp (t / 2) - 1), h]
  have hSU : (∑ i, U i) = Real.exp (t / 2) * S := (mul_sum ..).symm
  have hTot : t + (∑ i, U i) / 2 ≤ 2 + S / 2 := by
    rw [hSU]
    nlinarith only [mul_le_mul_of_nonneg_right hExp hS, htS, ht1]
  calc
    _ = c * Real.exp (t + (∑ i, U i) / 2) := by rw [Real.exp_add, mul_assoc]
    _ ≤ c * Real.exp (2 + S / 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTot) hc
    _ = _ := by rw [Real.exp_add]; unfold c S; ring

end WP
