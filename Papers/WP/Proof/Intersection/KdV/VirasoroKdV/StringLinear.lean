import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringProducts
import Papers.WP.Proof.Intersection.KdV.TimeSumsExchange

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem stringDerivation_timesSum (f : ℕ → TimeSeries) :
    stringDerivation (timesSum f) = f 0-shiftedTimes f+
      timesSum (fun i => stringDerivation (f i)) := by
  simp only [stringDerivation_apply, stringVectorField, spatialDerivative_timesSum,
    timeShift_timesSum, timesSum_sub]
  abel

theorem timesSum_at_zero (f : TimeSeries) :
    timesSum (fun i => if i=0 then f else 0) = MvPowerSeries.X 0*f := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_timesSum_as_products]
  simp only [mul_zero, apply_ite, map_zero]
  by_cases h0 : 0 ∈ d.support
  · simp [h0]
  · simp [h0, coeff_X_mul_of_not_support _ d 0 h0]

theorem virasoroLinear_smul (n : ℕ) :
    virasoroLinear n =
      timesSum (fun i => (lenardScale i : ℚ)⁻¹ • weightedTauGradient (i+n)) -
      weightedTauGradient (n+1) := by
  simp only [virasoroLinear, Algebra.smul_def]
  rfl

theorem inverse_lenardScale_step (i : ℕ) :
    (lenardScale i : ℚ)⁻¹ = (2*(i:ℚ)+1)*(lenardScale (i+1) : ℚ)⁻¹ := by
  have hi : (lenardScale i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lenardScale_pos i)
  have hi' : 2*(i:ℚ)+1 ≠ 0 := by positivity
  simp only [lenardScale_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- The infinite linear time sum has exactly the required shifted double-factorial coefficients. -/
theorem virasoroLinear_string_family (n i : ℕ) :
    (lenardScale i : ℚ)⁻¹ • ((2*((i+n):ℕ)+3 : ℚ) • weightedTauGradient (i+n)) -
      shiftedEntry (fun j => (lenardScale j : ℚ)⁻¹ • weightedTauGradient (j+(n+1))) i =
      (2*(n:ℚ)+4) • ((lenardScale i : ℚ)⁻¹ • weightedTauGradient (i+n)) -
      (if i=0 then weightedTauGradient n else 0) := by
  cases i with
  | zero =>
    simp only [lenardScale_zero, Nat.cast_one, inv_one, one_smul, zero_add,
      shiftedEntry, ↓reduceIte, sub_zero]
    module
  | succ i =>
    simp only [shiftedEntry, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      sub_zero, smul_smul]
    have he : i+(n+1) = i+1+n := by omega
    rw [he, inverse_lenardScale_step i, ← sub_smul]
    congr 1
    push_cast
    ring

theorem stringDerivation_virasoroLinear_succ (n : ℕ) :
    stringDerivation (virasoroLinear (n+1)) =
      (2*(n:ℚ)+4) • virasoroLinear n - MvPowerSeries.X 0*weightedTauGradient n := by
  rw [virasoroLinear_smul, map_sub, stringDerivation_timesSum]
  simp only [Derivation.map_smul, ← Nat.add_assoc, stringDerivation_weightedTauGradient_succ,
    lenardScale_zero, Nat.cast_one, inv_one, one_smul, zero_add]
  have hfamily := congrArg timesSum (funext (virasoroLinear_string_family n))
  rw [timesSum_sub, timesSum_shiftedEntry, timesSum_sub, timesSum_smul,
    timesSum_at_zero] at hfamily
  rw [virasoroLinear_smul, smul_sub]
  have hc : 2*((n+1:ℕ):ℚ)+3 = (2*(n:ℚ)+4)+1 := by push_cast; ring
  rw [hc, add_smul, one_smul]
  simp only [← Nat.add_assoc] at hfamily
  linear_combination hfamily

end WP.Analysis.DifferentialPolynomials
