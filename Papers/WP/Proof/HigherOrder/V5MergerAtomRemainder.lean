import Papers.WP.Proof.HigherOrder.V5LossOneRemainder
import Papers.WP.Proof.HigherOrder.V5SingleWeightRemainderAlgebra
import Papers.WP.Proof.HigherOrder.LinearRemainderAtoms
import Papers.WP.Proof.Marked.GenusExtensions

/-! The original merger atom with the single-weight finite product estimate.
Its normal hypotheses are individual lower-order cusp/profile errors and
known finite coefficients, not an assumed atom or operator remainder. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries Set

lemma actual_merger_atom_single_weight (P : PsiTheory) (g p L : ℕ)
    (hg : 2 ≤ g) (hp : 2 ≤ p) (hL : 2 ≤ L) (d : List ℕ) (hd : d.length = p - 1)
    (S κ : ℝ) (hS : (L : ℝ) ≤ S) (hκ : (L : ℝ) / (complexity g p : ℝ) ≤ κ)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (Cq : ℝ) (hCq : 0 ≤ Cq)
    (eC eProduct E : ℕ → ℝ) (heC : ∀ i, 0 ≤ eC i) (heProduct : ∀ i, 0 ≤ eProduct i) (hE : ∀ i, 0 ≤ E i)
    (hCusp : |cuspCorrection P g (p - 1) Y - truncationValue (formalCusp P Y (p - 1)) (L - 1)
        (1 / ((complexity g p : ℝ) - 1))| ≤ Cq * S ^ (L - 1) / ((complexity g p : ℝ) - 1) ^ (L - 1))
    (hProfile : ∀ j : ℕ, 1 ≤ j → j ≤ L - 1 → |profile P g d Y - truncationValue (formalProfile P Y d) j
        (1 / ((complexity g p : ℝ) - 1))| ≤ E j * S ^ j / ((complexity g p : ℝ) - 1) ^ j)
    (hcoeffC : ∀ i : ℕ, i < L - 1 → |PowerSeries.coeff i (formalCusp P Y (p - 1))| ≤ eC i * S ^ i)
    (hcoeffProduct : ∀ i : ℕ, i < L - 1 →
      |PowerSeries.coeff i (formalCusp P Y (p - 1) * formalProfile P Y d)| ≤ eProduct i * S ^ i) :
    |(W P g (p - 1) Y / W P g p Y) * profile P g d Y -
      truncationValue (PowerSeries.C (A Y) * complexityShift 1
        (PowerSeries.X * (formalCusp P Y (p - 1) * formalProfile P Y d))) L (1 / (complexity g p : ℝ))| ≤
      |A Y| * Real.exp (2 * κ + 1) * S ^ (L - 1) / (complexity g p : ℝ) ^ L *
        (Cq + (∑ i ∈ Finset.range (L - 1), eC i * E (L - 1 - i)) + ∑ i ∈ Finset.range (L - 1), eProduct i) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hh1 : (1 : ℝ) < complexity g p := by exact_mod_cast (show 1 < complexity g p by unfold complexity; omega)
  have hh2 : (2 : ℝ) ≤ complexity g p := by exact_mod_cast (show 2 ≤ complexity g p by unfold complexity; omega)
  have hd1 : 1 ≤ d.length := by omega
  have hstable : Stable g d.length := by unfold Stable; omega
  obtain ⟨hn, hu⟩ := (profile_monotone P g d hstable 0 (by omega) Y hY).2
  have hy : |profile P g d Y| ≤ 1 := by simpa only [abs_of_nonneg hn] using hu
  let EP := Cq + ∑ i ∈ Finset.range (L - 1), eC i * E (L - 1 - i)
  have hEP : 0 ≤ EP := add_nonneg hCq (Finset.sum_nonneg (fun i hi => mul_nonneg (heC i) (hE _)))
  have hprod := product_remainder_single_weight_uniform (cuspCorrection P g (p - 1) Y) (profile P g d Y)
    (formalCusp P Y (p - 1)) (formalProfile P Y d) (L - 1) (by omega)
    S ((complexity g p : ℝ) - 1) 1 Cq eC E hS0 (by linarith) (by norm_num) hCq heC hE hy hCusp hcoeffC hProfile
  have hprod' : |cuspCorrection P g (p - 1) Y * profile P g d Y -
      truncationValue (formalCusp P Y (p - 1) * formalProfile P Y d) (L - 1) (1 / ((complexity g p : ℝ) - 1))| ≤
      EP * S ^ (L - 1) / ((complexity g p : ℝ) - 1) ^ (L - 1) := by
    simpa only [EP, mul_one, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hprod
  have hb := actual_loss_one_shifted_remainder_single_weight
    (cuspCorrection P g (p - 1) Y * profile P g d Y) (A Y) EP
    (formalCusp P Y (p - 1) * formalProfile P Y d) eProduct L (by omega)
    1 1 S (complexity g p : ℝ) κ (by norm_num) (by norm_num) hS (by linarith) (by simpa using hh2) hκ
    hEP heProduct hcoeffProduct hprod'
  rw [merger_prefactor_eq_cusp P g p hg hp Y hY]
  simpa only [mul_one, EP, mul_assoc] using hb

#print axioms actual_merger_atom_single_weight
end WP.HigherOrder.V5
