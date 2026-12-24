import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1Completion
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.H1PhysicalEnergyLimit

/-! The genuine original-trace H1 extension has physical Dirichlet energy
at most twice the SAME original outer-strip energy. No coefficient, weak
energy, Cauchy, or surface-to-star comparison hypothesis is inserted. -/

noncomputable section

open MeasureTheory Set Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

/-- The local full-H1 inward extension with the exact physical factor two.
All modes, including the zero mode, occur in its explicit approximating
sequence. The density uses actual weak radial/angular derivatives. -/
theorem original_outer_H1_extension_energy (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    ∃ f gx gy : Plane → ℂ, ∃ leftTrace : ℝ → ℂ,
      hasCylinderH1Traces 0 R f gx gy leftTrace (fun theta => v (R, theta)) ∧
      cylinderH1Converges 0 R (originalInwardSequence ell R v) f gx gy ∧
      Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure 0 R) ∧
      (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure 0 R) ≤
        2 * physicalCylinderEnergy ell R (R + 1) v := by
  obtain ⟨f, gx, gy, qL, htr, hconv⟩ :=
    original_outer_H1_extension ell R hell hR hsmall v hv hperiod
  have hb (n : ℕ) : physicalCylinderEnergy ell 0 R (originalInwardSequence ell R v n) ≤
      2 * physicalCylinderEnergy ell R (R + 1) v := by
    have hb := original_outer_finite_extension_bound ell R hell hR.le hsmall
      (symmetricModeCutoff n) v hv hperiod
    change actualModeJacobianEnergy ell 0 R
      (actualFiniteModesPlane ell (symmetricModeCutoff n)
        (inwardFourierProfiles ell R (fun k => actualRadialCoefficient v k R))) ≤ _ at hb
    rw [actualFiniteModesPlane_energy ell 0 R hell.ne' _ _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)] at hb
    unfold originalInwardSequence
    rw [finite_modes_physical_energy _ _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)]
    exact hb
  have hweak := H1_limit_physical_energy_bound ell 0 R _ hell hR.le
    (originalInwardSequence ell R v) (originalInwardSequence_smooth ell R hell.ne' v)
      f gx gy hconv hb
  have hr := htr
  rcases hr with ⟨_, _, _, _, _, hx, hy, _, _, _⟩
  have hDmeas : AEStronglyMeasurable (cylinderWeakPhysicalDensity ell gx gy)
      (modeCellMeasure 0 R) :=
    (((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).aestronglyMeasurable).mul
      (hx.aestronglyMeasurable.norm.pow 2)).add
        (((continuous_conformal_density ell hell.ne').comp continuous_fst).aestronglyMeasurable.mul
          (hy.aestronglyMeasurable.norm.pow 2))
  have hnonneg : 0 ≤ᵐ[modeCellMeasure 0 R] cylinderWeakPhysicalDensity ell gx gy :=
    Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell gx gy)
  have hI : Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure 0 R) :=
    (lintegral_ofReal_ne_top_iff_integrable hDmeas hnonneg).mp
      (ne_of_lt (lt_of_le_of_lt hweak ENNReal.ofReal_lt_top))
  have hE : 0 ≤ physicalCylinderEnergy ell R (R + 1) v := by
    unfold physicalCylinderEnergy
    apply intervalIntegral.integral_nonneg (by linarith)
    intro r _
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro theta _
    positivity
  refine ⟨f, gx, gy, qL, htr, hconv, hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hDmeas]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hweak
  have hB : 0 ≤ 2 * physicalCylinderEnergy ell R (R + 1) v :=
    mul_nonneg (by norm_num) hE
  simpa only [ENNReal.toReal_ofReal hB] using hreal

end WP.V5.Stage1.FermiCollar
