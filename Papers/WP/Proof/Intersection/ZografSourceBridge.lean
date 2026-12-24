import Papers.WP.Proof.Intersection.TwoPointNormalizedRecurrence
import Papers.WP.Proof.Intersection.ZografRecurrence

/-! The polynomial one-point splitting source is exactly the factorial source
in Zograf's adjacent-difference recursion. -/
noncomputable section
namespace WP
open Polynomial
local notation "Z" => (Polynomial.X : Polynomial ℝ)

lemma coeff_twoPointForcing_of_mod_ne_zero (g n : ℕ) (hn : n%3 ≠ 0) :
    ((1+Z^3)^g).coeff n = 0 := by
  rw [coeff_twoPointForcing]
  apply Finset.sum_eq_zero
  intro j _
  simp only [show (n:ℤ) ≠ 3*(j:ℤ) by omega, ite_false]

lemma coeff_twoPointForcing_three_mul (g j : ℕ) (hj : j ≤ g) :
    ((1+Z^3)^g).coeff (3*j) = (g.choose j:ℝ) := by
  rw [coeff_twoPointForcing, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [show ((3*j:ℕ):ℤ) ≠ 3*(i:ℤ) by omega, ite_false]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

lemma choose_real_eq_factorial_ratio (g j : ℕ) (hj : j ≤ g) :
    (g.choose j:ℝ) = (g.factorial:ℝ)/((j.factorial:ℝ)*((g-j).factorial:ℝ)) := by
  apply (eq_div_iff (by positivity : (j.factorial:ℝ)*((g-j).factorial:ℝ) ≠ 0)).mpr
  have h := Nat.choose_mul_factorial_mul_factorial hj
  have h' : g.choose j * (j.factorial * (g-j).factorial) = g.factorial := by
    simpa only [Nat.mul_assoc] using h
  exact_mod_cast h'

/-- The source bridge holds throughout the degree range of the two polynomials. -/
theorem twoPointNormalizedSource_difference_of_le (g k : ℕ) (hk : k+2 ≤ 3*g) :
    twoPointNormalizedSource g (k+1) - twoPointNormalizedSource g k =
      zografDifferenceSource g k := by
  have hr : k%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r : k%3
  · have h₁ : (k+1)%3 ≠ 0 := by omega
    have h₂ : (k+1+1)%3 ≠ 0 := by omega
    unfold twoPointNormalizedSource
    rw [coeff_twoPointForcing_of_mod_ne_zero g _ h₁,
      coeff_twoPointForcing_of_mod_ne_zero g _ h₂]
    simp [zografDifferenceSource, r]
  · have hj : k/3+1 ≤ g := by omega
    have h₁ : (k+1)%3 ≠ 0 := by omega
    have h₂ : k+1+1=3*(k/3+1) := by omega
    unfold twoPointNormalizedSource
    rw [coeff_twoPointForcing_of_mod_ne_zero g _ h₁, h₂,
      coeff_twoPointForcing_three_mul g _ hj, choose_real_eq_factorial_ratio g _ hj]
    simp only [zografDifferenceSource, r, ite_true, mul_zero, sub_zero, twoPointNatWeight]
    rw [show 3*g-1-(k+1)=3*g-k-2 by omega]
    ring
  · have hj : k/3+1 ≤ g := by omega
    have h₁ : k+1=3*(k/3+1) := by omega
    have h₂ : (k+1+1)%3 ≠ 0 := by omega
    unfold twoPointNormalizedSource
    rw [coeff_twoPointForcing_of_mod_ne_zero g _ h₂, h₁,
      coeff_twoPointForcing_three_mul g _ hj, choose_real_eq_factorial_ratio g _ hj]
    simp only [zografDifferenceSource, r, show ¬(2:ℕ)=1 by decide, ite_false, ite_true,
      mul_zero, zero_sub, twoPointNatWeight]
    rw [show 3*g-1-k=3*g-k-1 by omega]
    ring

/-- The exact source bridge on the half interval used by Eq.(8). -/
theorem twoPointNormalizedSource_difference (g k : ℕ) (_hg : 2 ≤ g)
    (hk : 2*(k+2) ≤ 3*g-1) :
    twoPointNormalizedSource g (k+1) - twoPointNormalizedSource g k =
      zografDifferenceSource g k :=
  twoPointNormalizedSource_difference_of_le g k (by omega)

end WP

