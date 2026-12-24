import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.TimeSums
import Papers.WP.Proof.Intersection.KdV.TimeShiftKernel.Kernel

/-! Exchange and time-shift formulas for arbitrary infinite-variable formal series.
Every coefficient is computed by a finite sum over the monomial's support.
No support bound on either the family or the component series is imposed. -/

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Each iterated time sum has a single finite double-sum formula at a fixed coefficient. -/
theorem coeff_timesSum_timesSum (f : ℕ → ℕ → TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (timesSum (fun i => timesSum (f i))) =
      ∑ i ∈ d.support, ∑ j ∈ d.support,
        MvPowerSeries.coeff d (MvPowerSeries.X i * (MvPowerSeries.X j * f i j)) := by
  rw [coeff_timesSum_as_products]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← timesSum_mul_left, coeff_timesSum_as_products]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact mul_left_comm _ _ _

/-- Locally finite time sums commute, with no finite-variable or support assumption. -/
theorem timesSum_timesSum_comm (f : ℕ → ℕ → TimeSeries) :
    timesSum (fun i => timesSum (fun j => f i j)) =
      timesSum (fun j => timesSum (fun i => f i j)) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_timesSum_timesSum, coeff_timesSum_timesSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact mul_left_comm _ _ _

/-- The shifted coefficient family commutes with an unshifted locally finite sum. -/
theorem shiftedTimes_timesSum_comm (f : ℕ → ℕ → TimeSeries) :
    shiftedTimes (fun i => timesSum (fun j => f i j)) =
      timesSum (fun j => shiftedTimes (fun i => f i j)) := by
  change timesSum (shiftedEntry (fun i => timesSum (fun j => f i j))) =
    timesSum (fun j => timesSum (shiftedEntry (fun i => f i j)))
  have h : shiftedEntry (fun i => timesSum (fun j => f i j)) =
      fun i => timesSum (fun j => shiftedEntry (fun k => f k j) i) := by
    funext i
    cases i with
    | zero =>
      simp only [shiftedEntry]
      apply MvPowerSeries.ext
      intro d
      simp
    | succ i => simp only [shiftedEntry, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
  rw [h]
  exact timesSum_timesSum_comm _

/-- Additivity of the genuine shifted infinite time sum. -/
theorem shiftedTimes_add_entries (f g : ℕ → TimeSeries) :
    shiftedTimes (fun i => f i + g i) = shiftedTimes f + shiftedTimes g := by
  change timesSum (shiftedEntry (fun i => f i + g i)) =
    timesSum (shiftedEntry f) + timesSum (shiftedEntry g)
  rw [← timesSum_add]
  apply congrArg timesSum
  funext i
  cases i <;> simp [shiftedEntry]

/-- Exact product rule for the actual time-shift derivation acting on a time sum. -/
theorem timeShift_timesSum (f : ℕ → TimeSeries) :
    timeShift (timesSum f) = shiftedTimes f + timesSum (fun i => timeShift (f i)) := by
  unfold timeShift
  simp_rw [pderiv_timesSum]
  rw [shiftedTimes_add_entries, shiftedTimes_timesSum_comm]

end WP.Analysis.DifferentialPolynomials
