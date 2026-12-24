import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.SpatialLenard
import Papers.WP.Proof.Intersection.KdV.TimeShiftKernel.Kernel

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The string vector field on arbitrary rational formal time series. -/
def stringVectorField (f : TimeSeries) : TimeSeries := spatialDerivative f-timeShift f

theorem spatialDerivative_timeShift (f : TimeSeries) :
    spatialDerivative (timeShift f) = timeShift (spatialDerivative f) := by
  rw [timeShift, pderiv_shiftedTimes]
  simp only [shiftedEntry, ↓reduceIte, zero_add]
  apply congrArg shiftedTimes
  funext i
  exact timeSeries_pderiv_comm f 0 i

/-- Buryak's constant-residual step, with no finite-support assumption:
a string-invariant series with zero second spatial derivative is constant. -/
theorem eq_constant_of_string_of_spatial_twice (f : TimeSeries)
    (hS : stringVectorField f = 0)
    (hD : spatialDerivative (spatialDerivative f) = 0) :
    f = MvPowerSeries.C (MvPowerSeries.coeff 0 f) := by
  have he : spatialDerivative f = timeShift f := sub_eq_zero.mp hS
  have hTD : timeShift (spatialDerivative f) = 0 := by
    rw [← spatialDerivative_timeShift, ← he, hD]
  have hc := eq_constant_of_timeShift_eq_zero (spatialDerivative f) hTD
  have hT : timeShift f = MvPowerSeries.C (MvPowerSeries.coeff 0 (spatialDerivative f)) := by
    exact he.symm.trans hc
  exact ((timeShift_eq_constant_iff _ _).mp hT).2

end WP.Analysis.DifferentialPolynomials
