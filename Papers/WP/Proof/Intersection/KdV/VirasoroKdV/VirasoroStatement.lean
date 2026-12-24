import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.FullVirasoro

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem weightedTauGradient_as_partial (n : ℕ) :
    weightedTauGradient n = (lenardScale (n+1) : ℚ) •
      MvPowerSeries.pderiv n topologicalTauPotential := by
  rw [pderiv_topologicalTauPotential, weightedTauGradient]

theorem weightedTauHessian_as_partial (i j : ℕ) :
    weightedTauHessian i j =
      ((lenardScale (i+1) : ℚ)*(lenardScale (j+1) : ℚ)) •
        MvPowerSeries.pderiv i (MvPowerSeries.pderiv j topologicalTauPotential) := by
  rw [weightedTauHessian, weightedTauGradient, Derivation.map_smul]
  simp only [weightedTimeDerivative, Derivation.smul_apply, pderiv_tauGradient,
    smul_smul, topologicalTauPotential_hessian]
  congr 1
  ring

theorem weightedTauGradient_product_as_partial (i j : ℕ) :
    weightedTauGradient i*weightedTauGradient j =
      ((lenardScale (i+1) : ℚ)*(lenardScale (j+1) : ℚ)) •
        (MvPowerSeries.pderiv i topologicalTauPotential*
          MvPowerSeries.pderiv j topologicalTauPotential) := by
  rw [weightedTauGradient_as_partial, weightedTauGradient_as_partial]
  simp only [Algebra.smul_def, map_mul]
  ring

theorem virasoroLinear_as_partial (n : ℕ) :
    virasoroLinear n =
      timesSum (fun i => ((lenardScale (i+n+1) : ℚ)/(lenardScale i : ℚ)) •
        MvPowerSeries.pderiv (i+n) topologicalTauPotential) -
      (lenardScale (n+2) : ℚ) • MvPowerSeries.pderiv (n+1) topologicalTauPotential := by
  rw [virasoroLinear_smul]
  simp only [weightedTauGradient_as_partial, smul_smul]
  congr 1
  apply congrArg timesSum
  funext i
  congr 1
  rw [div_eq_mul_inv, mul_comm]

theorem virasoroQuadratic_as_partial (n : ℕ) :
    virasoroHessian n+virasoroGradientProduct n =
      antiSum n (fun i j => ((lenardScale (i+1) : ℚ)*(lenardScale (j+1) : ℚ)) •
        (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j topologicalTauPotential) +
          MvPowerSeries.pderiv i topologicalTauPotential*
            MvPowerSeries.pderiv j topologicalTauPotential)) := by
  rw [virasoroHessian, virasoroGradientProduct, ← antiSum_add]
  apply congrArg (antiSum n)
  funext i j
  rw [weightedTauHessian_as_partial, weightedTauGradient_product_as_partial, smul_add]

/-- The full Virasoro equation in ordinary time derivatives, with all double
factorials and the exceptional constant explicit. This is twice the usual DVV
normalization; `lenardScale k=(2k-1)!!`. The potential is the actual construction. -/
theorem topologicalTauPotential_virasoro_equation (n : ℕ) :
    2*((lenardScale (n+2) : ℚ) • MvPowerSeries.pderiv (n+1) topologicalTauPotential) =
      2*timesSum (fun i => ((lenardScale (i+n+1) : ℚ)/(lenardScale i : ℚ)) •
        MvPowerSeries.pderiv (i+n) topologicalTauPotential) +
      antiSum n (fun i j => ((lenardScale (i+1) : ℚ)*(lenardScale (j+1) : ℚ)) •
        (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j topologicalTauPotential) +
          MvPowerSeries.pderiv i topologicalTauPotential*
            MvPowerSeries.pderiv j topologicalTauPotential)) +
      MvPowerSeries.C (if n=0 then (1/4:ℚ) else 0) := by
  have h := topologicalTauPotential_virasoro n
  rw [virasoroResidual, virasoroLinear_as_partial] at h
  have hQ := virasoroQuadratic_as_partial n
  linear_combination -h+hQ

end WP.Analysis.DifferentialPolynomials
