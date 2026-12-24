import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1PartialSums

/-! Genuine local H1 recovery of the ORIGINAL outer trace. The only ordinary
input is the precisely approved cylinder completion theorem; Fourier
summability, the three-component Cauchy input and the full original trace
limit have all been proved for the actual profiles. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

/-- A true local H1 extension with the entire original boundary function,
not a prescribed coefficient datum or a wanted convergence assumption.
The same explicitly constructed finite-mode sequence converges in H1. -/
theorem original_outer_H1_extension (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    ∃ f gx gy : Plane → ℂ, ∃ leftTrace : ℝ → ℂ,
      hasCylinderH1Traces 0 R f gx gy leftTrace (fun theta => v (R, theta)) ∧
      cylinderH1Converges 0 R (originalInwardSequence ell R v) f gx gy := by
  have hsmooth := originalInwardSequence_smooth ell R hell.ne' v
  have hcauchy := originalInwardSequence_H1_cauchy ell R hell hR.le hsmall v hv hperiod
  obtain ⟨f, gx, gy, qL, qR, htr, hconv, hleft, _hright⟩ :=
    ApprovedClassical.cylinder_h1_completion_gluing.1 0 R hR
      (originalInwardSequence ell R v) hsmooth hcauchy
  rcases htr with ⟨hw, hpf, hpx, hpy, hf, hx, hy, hqL, _hqR, _happrox⟩
  have hp : MemLp (fun theta => v (R, theta)) 2 circleMeasure := by
    unfold circleMeasure
    rw [← restrict_Ioc_eq_restrict_Icc]
    have hc : Continuous (fun theta : ℝ => v (R, theta)) :=
      hv.continuous.comp (continuous_const.prodMk continuous_id)
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact ((hc.norm.pow 2).intervalIntegrable 0 1).1
  have htrace := originalInwardSequence_original_trace_converges ell R v hv.continuous
  refine ⟨f, gx, gy, qL, ?_, hconv⟩
  exact ⟨hw, hpf, hpx, hpy, hf, hx, hy, hqL, hp,
    originalInwardSequence ell R v, hsmooth, hconv, hleft, htrace⟩

end WP.V5.Stage1.FermiCollar
