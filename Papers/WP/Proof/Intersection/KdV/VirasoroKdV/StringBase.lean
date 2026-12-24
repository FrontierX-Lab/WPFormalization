import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringLinear
import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.ConstantInduction

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem unscale_weightedTauGradient (i : ℕ) :
    (lenardScale (i+1) : ℚ)⁻¹ • weightedTauGradient i = tauGradient i := by
  have hi : (lenardScale (i+1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos (i+1))
  rw [weightedTauGradient, smul_smul, inv_mul_cancel₀ hi, one_smul]

theorem virasoroLinear_zero_string_family (i : ℕ) :
    (lenardScale i : ℚ)⁻¹ • stringDerivation (weightedTauGradient i) -
      shiftedEntry (fun j => (lenardScale j : ℚ)⁻¹ • weightedTauGradient j) i =
      (2 : ℚ) • shiftedEntry tauGradient i +
      (if i=0 then MvPowerSeries.X 0 else 0) := by
  cases i with
  | zero =>
    simp only [shiftedEntry, lenardScale_zero, Nat.cast_one, inv_one, one_smul,
      ↓reduceIte, smul_zero, sub_zero, zero_add]
    exact stringDerivation_gradient_zero
  | succ i =>
    simp only [stringDerivation_weightedTauGradient_succ, shiftedEntry,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero, smul_smul]
    rw [inverse_lenardScale_step i, ← sub_smul]
    calc
      _ = (2 : ℚ) • ((lenardScale (i+1) : ℚ)⁻¹ • weightedTauGradient i) := by
        rw [smul_smul]
        congr 1
        ring
      _ = _ := by rw [unscale_weightedTauGradient]

theorem two_mul_stringQuadratic : 2*stringQuadratic = MvPowerSeries.X 0^2 := by
  have hc : (2 : TimeSeries)*MvPowerSeries.C (1/2 : ℚ) = 1 := by
    have h : (MvPowerSeries.C (2 : ℚ)*MvPowerSeries.C (1/2 : ℚ) : TimeSeries) = 1 := by
      rw [← map_mul]
      norm_num
    simpa only [map_ofNat] using h
  rw [stringQuadratic, ← mul_assoc, hc, one_mul]

/-- The initial linear Virasoro residual is string-invariant, directly from
full string and the exact scale ratios. -/
theorem stringDerivation_virasoroLinear_zero : stringDerivation (virasoroLinear 0) = 0 := by
  rw [virasoroLinear_smul, map_sub, stringDerivation_timesSum]
  simp only [Nat.add_zero, Derivation.map_smul, lenardScale_zero, Nat.cast_one,
    inv_one, one_smul, stringDerivation_weightedTauGradient_succ, Nat.cast_zero,
    mul_zero, zero_add]
  have hf := congrArg timesSum (funext virasoroLinear_zero_string_family)
  rw [timesSum_sub, timesSum_shiftedEntry, timesSum_add, timesSum_smul,
    timesSum_shiftedEntry, timesSum_at_zero] at hf
  have hs : weightedTauGradient 0 = shiftedTimes tauGradient+stringQuadratic := by
    have h := topologicalTauPotential_string
    simp only [pderiv_topologicalTauPotential] at h
    simpa [weightedTauGradient, lenardScale, stringQuadratic] using h
  have htwo := two_mul_stringQuadratic
  simp only [two_smul, show (3 : ℚ) = 1+1+1 by norm_num,
    add_smul, one_smul] at hf ⊢
  linear_combination hf-2*hs-htwo

end WP.Analysis.DifferentialPolynomials
