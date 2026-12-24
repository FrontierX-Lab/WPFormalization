import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.AntiLowering

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem stringDerivation_weightedTauGradient (i : ℕ) :
    stringDerivation (weightedTauGradient i) =
      (if i=0 then 0 else (2*(i:ℚ)+1) • weightedTauGradient (i-1)) +
      (if i=0 then MvPowerSeries.X 0 else 0) := by
  cases i with
  | zero => simpa using stringDerivation_gradient_zero
  | succ i =>
    rw [stringDerivation_weightedTauGradient_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
    congr 1
    push_cast
    ring

theorem antiSum_left_boundary (n : ℕ) (f : ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if i=0 then f j else 0) = f n := by
  simp [antiSum]

theorem antiSum_right_boundary (n : ℕ) (f : ℕ → TimeSeries) :
    antiSum (n+1) (fun i j => if j=0 then f i else 0) = f n := by
  rw [antiSum_swap, antiSum_left_boundary]

theorem stringDerivation_gradient_product (i j : ℕ) :
    stringDerivation (weightedTauGradient i*weightedTauGradient j) =
      (if i=0 then 0 else (2*(i:ℚ)+1) • (weightedTauGradient (i-1)*weightedTauGradient j)) +
      (if j=0 then 0 else (2*(j:ℚ)+1) • (weightedTauGradient i*weightedTauGradient (j-1))) +
      (if i=0 then MvPowerSeries.X 0*weightedTauGradient j else 0) +
      (if j=0 then weightedTauGradient i*MvPowerSeries.X 0 else 0) := by
  simp only [Derivation.leibniz, smul_eq_mul, stringDerivation_weightedTauGradient]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [hi, hj, mul_comm, add_comm]

/-- String lowers every product trace, with its exact spatial boundary term. -/
theorem stringDerivation_virasoroGradientProduct (n : ℕ) :
    stringDerivation (virasoroGradientProduct (n+1)) =
      (2*(n:ℚ)+4) • virasoroGradientProduct n +
      2*MvPowerSeries.X 0*weightedTauGradient n := by
  simp only [virasoroGradientProduct, antiSum, map_sum]
  change antiSum (n+1) (fun i j =>
    stringDerivation (weightedTauGradient i*weightedTauGradient j)) = _
  simp only [stringDerivation_gradient_product, antiSum_add]
  rw [antiSum_weighted_lower_left n (fun i j => weightedTauGradient i*weightedTauGradient j),
    antiSum_weighted_lower_right n (fun i j => weightedTauGradient i*weightedTauGradient j),
    antiSum_lowering_coefficients, antiSum_left_boundary, antiSum_right_boundary]
  simp only [antiSum]
  ring

end WP.Analysis.DifferentialPolynomials
