import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.SpatialLenard

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem spatialDerivative_C_mul (a : ℚ) (f : TimeSeries) :
    spatialDerivative (MvPowerSeries.C a*f) =
      MvPowerSeries.C a*spatialDerivative f := by
  simp [Derivation.leibniz, smul_eq_mul]

@[simp] theorem iterate_spatialDerivative_C_mul (a : ℚ) (f : TimeSeries) (k : ℕ) :
    (spatialDerivative : TimeSeries → TimeSeries)^[k] (MvPowerSeries.C a*f) =
      MvPowerSeries.C a*((spatialDerivative : TimeSeries → TimeSeries)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih,
      spatialDerivative_C_mul, Function.iterate_succ_apply']

theorem formalLenardOperator_add (f g : TimeSeries) :
    formalLenardOperator (f+g) = formalLenardOperator f+formalLenardOperator g := by
  simp only [formalLenardOperator, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_add]
  ring

theorem formalLenardOperator_sub (f g : TimeSeries) :
    formalLenardOperator (f-g) = formalLenardOperator f-formalLenardOperator g := by
  simp only [formalLenardOperator, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_sub]
  ring

theorem formalLenardOperator_C_mul (a : ℚ) (f : TimeSeries) :
    formalLenardOperator (MvPowerSeries.C a*f) =
      MvPowerSeries.C a*formalLenardOperator f := by
  simp only [formalLenardOperator, spatialDerivative_C_mul,
    iterate_spatialDerivative_C_mul]
  ring

theorem spatialDerivative_timesSum (f : ℕ → TimeSeries) :
    spatialDerivative (timesSum f) = f 0 + timesSum (fun i => spatialDerivative (f i)) :=
  pderiv_timesSum f 0

theorem spatialDerivative_twice_timesSum (f : ℕ → TimeSeries) :
    spatialDerivative (spatialDerivative (timesSum f)) =
      2*spatialDerivative (f 0) +
      timesSum (fun i => spatialDerivative (spatialDerivative (f i))) := by
  rw [spatialDerivative_timesSum, map_add, spatialDerivative_timesSum]
  ring

theorem spatialDerivative_three_timesSum (f : ℕ → TimeSeries) :
    (spatialDerivative : TimeSeries → TimeSeries)^[3] (timesSum f) =
      3*spatialDerivative (spatialDerivative (f 0)) +
      timesSum (fun i => (spatialDerivative : TimeSeries → TimeSeries)^[3] (f i)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    spatialDerivative_timesSum, map_add]
  ring

/-- Product rule for the locally finite time sum and the third-order Lenard operator. -/
theorem formalLenardOperator_timesSum (f : ℕ → TimeSeries) :
    formalLenardOperator (timesSum f) =
      timesSum (fun i => formalLenardOperator (f i)) +
      2*formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)*f 0 +
      3*MvPowerSeries.C (1/4)*spatialDerivative (spatialDerivative (f 0)) := by
  simp only [formalLenardOperator, spatialDerivative_timesSum,
    spatialDerivative_three_timesSum, timesSum_add, timesSum_mul_left]
  ring

theorem four_mul_quarter_times : (4 : TimeSeries)*MvPowerSeries.C (1/4 : ℚ) = 1 := by
  have h : (MvPowerSeries.C (4 : ℚ)*MvPowerSeries.C (1/4 : ℚ) : TimeSeries) = 1 := by
    rw [← map_mul]
    norm_num
  simpa only [map_ofNat] using h

end WP.Analysis.DifferentialPolynomials
