import Papers.WP.Proof.HigherOrder.V5ActualPathChildSummability
import Papers.WP.Proof.HigherOrder.ComplexShiftBounds

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma complex_shift_coefficient_sum (c : ℂ) (f : ℕ → PowerSeries ℂ)
    (hf : ∀ i, Summable (fun l => PowerSeries.coeff i (f l))) :
    ComplexCanonical.complexityShift c (ComplexCanonical.coefficientSum f) =
      ComplexCanonical.coefficientSum (fun l => ComplexCanonical.complexityShift c (f l)) := by
  ext n
  simp only [ComplexCanonical.complexityShift,ComplexCanonical.shiftVariable,
    complex_shift_coeff_sum,ComplexCanonical.coefficientSum,PowerSeries.coeff_mk]
  have hs : ∀ i ∈ Finset.range (n+1), Summable (fun l : ℕ =>
      PowerSeries.coeff i (f l)*PowerSeries.coeff (n-i) (((1-PowerSeries.C c*PowerSeries.X : PowerSeries ℂ)⁻¹)^i)) :=
    fun i hi => (hf i).mul_right _
  rw [Summable.tsum_finsetSum hs]
  apply Finset.sum_congr rfl
  intro i hi
  exact (tsum_mul_right).symm

end WP.HigherOrder.V5
