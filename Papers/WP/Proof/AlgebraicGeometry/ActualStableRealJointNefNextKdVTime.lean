import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVJet
import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.WeightedDerivatives

/-! The weighted Hessian and the zeroth-time derivatives of the topological solution. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

theorem jet_weighted_hessian (m n : ℕ) :
    formalEvolutionHom topologicalInitialJet (tauOmega4 m n) =
      4 * weightedTauHessian m n := by
  have hm : (lenardScale (m + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos _)
  have hn : (lenardScale (n + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos _)
  have he : (4 : TimeSeries) = MvPowerSeries.C (4 : ℚ) :=
    (map_ofNat (MvPowerSeries.C : ℚ →+* TimeSeries) 4).symm
  simp only [weightedTauHessian, weightedTauGradient, weightedTimeDerivative,
    Derivation.smul_apply, Derivation.map_smul, pderiv_tauGradient, formalTauHessian,
    tauOmega, map_mul, formalEvolutionHom_C]
  simp only [MvPowerSeries.smul_eq_C_mul, he]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  have hh : (4 : ℚ) * (lenardScale (n + 1) : ℚ) * lenardScale (m + 1) *
      ((lenardScale (m + 1) : ℚ)⁻¹ * (lenardScale (n + 1) : ℚ)⁻¹ * (1 / 4)) = 1 := by
    field_simp
  rw [← map_mul, hh, map_one, one_mul]

theorem jet_weighted_resolvent (m : ℕ) :
    formalEvolutionHom topologicalInitialJet (resolventCoefficient (m + 1)) =
      weightedTauHessian m 0 := by
  rw [weightedTauHessian_zero_right, spatialDerivative_weightedTauGradient]

theorem jet_weighted_initial (m : ℕ) :
    4 * weightedTauHessian m 1 =
      12 * weightedTauHessian (m + 1) 0 -
      12 * weightedTauHessian 0 0 * weightedTauHessian m 0 -
      2 * spatialDerivative (spatialDerivative (weightedTauHessian m 0)) := by
  have h := congrArg (formalEvolutionHom topologicalInitialJet) (jet_hessian_initial m)
  rw [← resolventCoefficient_one] at h
  simpa only [map_sub, map_mul, map_ofNat, jet_weighted_hessian,
    ← spatialDerivative_formalEvolutionHom, jet_weighted_resolvent,
    Function.iterate_succ_apply', Function.iterate_zero_apply] using h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
