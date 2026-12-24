import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialBounds
import Mathlib.Data.Nat.Choose.Sum

/-! The leading coefficient of the literal Huang detector is nonzero. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceReview

open Polynomial Finset

set_option maxHeartbeats 0 in
-- The limit term unfolds both polynomial powers and their highest-degree coefficients.
private theorem detector_topCoefficient_term {a : ℝ} (ha : a ≠ 0) {Q j : ℕ} (hj : j ≤ Q) :
    let u : Polynomial ℝ := C a⁻¹ * Polynomial.X
    let p := C (Q.choose j : ℝ) * u ^ j * (1 - u) ^ (Q - j)
    p.natDegree = Q ∧ p.coeff Q = (a⁻¹) ^ Q * ((-1 : ℝ) ^ (Q - j) * (Q.choose j : ℝ)) := by
  let u : Polynomial ℝ := C a⁻¹ * Polynomial.X
  let v : Polynomial ℝ := 1 - u
  let c : ℝ := Q.choose j
  have haInv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hu : u.natDegree = 1 := natDegree_C_mul_X _ haInv
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  have hv : v.natDegree = 1 := by
    dsimp only [v]
    exact (natDegree_sub_eq_right_of_natDegree_lt (by simp [hu])).trans hu
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
  have huL : u.leadingCoeff = a⁻¹ := leadingCoeff_C_mul_X _
  have hvL : v.leadingCoeff = -a⁻¹ := by
    unfold v
    have hd : (1 : Polynomial ℝ).degree < u.degree := by
      rw [degree_one, degree_eq_natDegree hu₀, hu]
      norm_num
    rw [leadingCoeff_sub_of_degree_lt' hd, huL]
  have hD : (C c * u ^ j * v ^ (Q - j)).natDegree = Q := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hu₀)) (pow_ne_zero _ hv₀),
      natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ hu₀), natDegree_C,
      natDegree_pow, natDegree_pow, hu, hv]
    omega
  refine ⟨hD, ?_⟩
  change (C c * u ^ j * v ^ (Q - j)).coeff Q = _
  have hC := coeff_natDegree (p := C c * u ^ j * v ^ (Q - j))
  rw [hD] at hC
  rw [hC, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_pow, leadingCoeff_pow, huL, hvL, neg_eq_neg_one_mul, mul_pow]
  have hh : (a⁻¹) ^ j * (a⁻¹) ^ (Q - j) = (a⁻¹) ^ Q := by rw [← pow_add, Nat.add_sub_of_le hj]
  calc
    _ = ((a⁻¹) ^ j * (a⁻¹) ^ (Q - j)) * ((-1 : ℝ) ^ (Q - j) * c) := by ring
    _ = _ := by rw [hh]

set_option maxHeartbeats 0 in
-- The exact degree computes a full binomial tail for the top coefficient.
/-- The alternating leading coefficients sum to the smaller binomial
coefficient. This gives exact, rather than only bounded, degree in J.12. -/
theorem detectorPolynomial_natDegree {a theta : ℝ} (ha : a ≠ 0)
    (hθ : theta ∈ Set.Ioo 0 1) {Q : ℕ} (hQ : 1 ≤ Q) :
    (detectorPolynomial a theta Q).natDegree = Q := by
  let k := detectorIndex theta Q
  obtain ⟨hk, hkQ⟩ := detectorIndex_bounds theta hθ Q hQ
  change 1 ≤ k at hk
  change k ≤ Q at hkQ
  let u : Polynomial ℝ := C a⁻¹ * Polynomial.X
  let p (j : ℕ) : Polynomial ℝ := C (Q.choose j : ℝ) * u ^ j * (1 - u) ^ (Q - j)
  have hD : (detectorPolynomial a theta Q).natDegree ≤ Q := by
    unfold detectorPolynomial
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (detector_topCoefficient_term ha (mem_Icc.mp hj).2).1.le
  have hCoeff : (detectorPolynomial a theta Q).coeff Q =
      (a⁻¹) ^ Q * (∑ j ∈ Icc k Q, (-1 : ℝ) ^ (Q - j) * (Q.choose j : ℝ)) := by
    change (∑ j ∈ Icc k Q, p j).coeff Q = _
    rw [finsetSum_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (detector_topCoefficient_term ha (mem_Icc.mp hj).2).2
  have hReverse : (∑ j ∈ Icc k Q, (-1 : ℝ) ^ (Q - j) * (Q.choose j : ℝ)) =
      ∑ i ∈ range (Q - k + 1), (-1 : ℝ) ^ i * (Q.choose i : ℝ) := by
    refine Finset.sum_bij (fun j _ => Q - j) ?_ ?_ ?_ ?_
    · intro j hj
      have h := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro i hi j hj hEq
      have hi' := (mem_Icc.mp hi).2
      have hj' := (mem_Icc.mp hj).2
      omega
    · intro i hi
      have hi' := mem_range.mp hi
      exact ⟨Q - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Nat.choose_symm (mem_Icc.mp hj).2]
  have hAlternating : (∑ i ∈ range (Q - k + 1), (-1 : ℝ) ^ i * (Q.choose i : ℝ)) =
      (-1 : ℝ) ^ (Q - k) * ((Q - 1).choose (Q - k) : ℝ) := by
    have h := Int.alternating_sum_range_choose_eq_choose (n:=Q - 1) (m:=Q - k)
    rw [show Q - 1 + 1 = Q by omega] at h
    exact_mod_cast h
  have hChoose : ((Q - 1).choose (Q - k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : Q - k ≤ Q - 1)).ne'
  have hNonzero : (detectorPolynomial a theta Q).coeff Q ≠ 0 := by
    rw [hCoeff, hReverse, hAlternating]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hChoose)
  exact hD.antisymm (le_natDegree_of_ne_zero hNonzero)

end WP.V5.Spectral.ActualTraceReview
