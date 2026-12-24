import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.SpatialRecursion

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem timeShift_add (f g : TimeSeries) : timeShift (f+g) = timeShift f+timeShift g := by
  change timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i (f+g))) =
    timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i f)) +
      timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i g))
  rw [← timesSum_add]
  apply congrArg timesSum
  funext k
  cases k <;> simp [shiftedEntry, map_add]

theorem timeShift_smul (a : ℚ) (f : TimeSeries) : timeShift (a • f) = a • timeShift f := by
  change timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i (a • f))) =
    a • timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i f))
  rw [← timesSum_smul]
  apply congrArg timesSum
  funext k
  cases k <;> simp [shiftedEntry, Derivation.map_smul]

theorem timeShift_mul (f g : TimeSeries) : timeShift (f*g) = timeShift f*g+f*timeShift g := by
  change timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i (f*g))) =
    timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i f))*g +
      f*timesSum (shiftedEntry (fun i => MvPowerSeries.pderiv i g))
  rw [← timesSum_mul, ← timesSum_mul_left, ← timesSum_add]
  apply congrArg timesSum
  funext k
  cases k <;> simp [shiftedEntry, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

/-- The actual locally finite time shift, bundled as a derivation. -/
def timeShiftDerivation : Derivation ℚ TimeSeries TimeSeries where
  toLinearMap :=
    { toFun := timeShift
      map_add' := timeShift_add
      map_smul' := timeShift_smul }
  map_one_eq_zero' := by
    apply MvPowerSeries.ext
    intro d
    simp [timeShift, coeff_shiftedTimes]
  leibniz' f g := by
    change timeShift (f*g) = f*timeShift g+g*timeShift f
    rw [timeShift_mul]
    ring

/-- The actual string vector field, now bundled with its proved Leibniz rule. -/
def stringDerivation : Derivation ℚ TimeSeries TimeSeries :=
  spatialDerivative-timeShiftDerivation

@[simp] theorem stringDerivation_apply (f : TimeSeries) :
    stringDerivation f = stringVectorField f := rfl

theorem stringDerivation_spatial_commute (f : TimeSeries) :
    stringDerivation (spatialDerivative f) = spatialDerivative (stringDerivation f) := by
  simp only [stringDerivation_apply, stringVectorField, map_sub, spatialDerivative_timeShift]

theorem stringDerivation_pderiv_succ (i : ℕ) (f : TimeSeries) :
    stringDerivation (MvPowerSeries.pderiv (i+1) f) =
      MvPowerSeries.pderiv (i+1) (stringDerivation f) + MvPowerSeries.pderiv i f := by
  simp only [stringDerivation_apply, stringVectorField, map_sub, pderiv_timeShift]
  rw [timeSeries_pderiv_comm f (i+1) 0]
  abel

theorem stringDerivation_potential :
    stringDerivation topologicalTauPotential = stringQuadratic := by
  rw [stringDerivation_apply, stringVectorField]
  change MvPowerSeries.pderiv 0 topologicalTauPotential -
    shiftedTimes (fun i => MvPowerSeries.pderiv i topologicalTauPotential) = _
  rw [topologicalTauPotential_string]
  change _ = MvPowerSeries.C (1/2)*MvPowerSeries.X 0^2
  abel

theorem stringDerivation_gradient_zero :
    stringDerivation (weightedTauGradient 0) = MvPowerSeries.X 0 := by
  have hg : weightedTauGradient 0 = spatialDerivative topologicalTauPotential := by
    simp [weightedTauGradient, lenardScale, pderiv_topologicalTauPotential, spatialDerivative]
  rw [hg, stringDerivation_spatial_commute, stringDerivation_potential,
    pderiv_stringQuadratic]
  simp

theorem stringDerivation_weightedTauGradient_succ (n : ℕ) :
    stringDerivation (weightedTauGradient (n+1)) =
      (2*(n:ℚ)+3) • weightedTauGradient n := by
  have h := stringDerivation_pderiv_succ n topologicalTauPotential
  rw [stringDerivation_potential, pderiv_stringQuadratic] at h
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add,
    pderiv_topologicalTauPotential] at h
  rw [weightedTauGradient, Derivation.map_smul, h, weightedTauGradient, smul_smul]
  congr 1
  simp only [lenardScale_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

end WP.Analysis.DifferentialPolynomials
