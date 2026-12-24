import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalH1PhysicalEnergyContinuity
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2CoefficientContinuity

/-! The original finite-mode bound is passed through the SAME H1 trace
approximation. Its actual trace, rather than a continuous replacement,
supplies all inward coefficients, including the zero mode. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem original_inward_mode_energy (ell R : ℝ) (hell : ell ≠ 0)
    (c : ℤ → ℂ) (k : ℤ) :
    physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R c k) =
        (2 * Real.pi * |(k : ℝ)|) *
          Real.tanh ((2 * Real.pi * |(k : ℝ)|) * collarConformalCoordinate ell R) *
            ‖c k‖ ^ 2 := by
  unfold inwardFourierProfiles
  rw [physicalModeEnergy_inner ell _ R hell _ (contDiff_complexFreeMode _ _ _),
    complexFreeMode_energy]

theorem original_weak_trace_finite_inward_budget (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) (s : Finset ℤ) :
    (∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (actualCircleCoefficient qL) k)) ≤
        2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1) := by
  rcases ht with ⟨_hw, _hp, _hpx, _hpy, _hf, hx, hy, hqL, _hqR,
    seq, hsmooth, hconv, htraceL, _htraceR⟩
  let w : ℤ → ℝ := fun k => (2 * Real.pi * |(k : ℝ)|) *
    Real.tanh ((2 * Real.pi * |(k : ℝ)|) * collarConformalCoordinate ell R)
  have hq : MemLp qL 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simpa only [circleMeasure, restrict_Ioc_eq_restrict_Icc] using hqL
  have hseq (n : ℕ) : MemLp (fun theta => seq n (R, theta)) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc : Continuous (fun theta : ℝ => seq n (R, theta)) :=
      (hsmooth n).1.continuous.comp (continuous_const.prodMk continuous_id)
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).intervalIntegrable 0 1).1
  have hcoeff (k : ℤ) : Tendsto
      (fun n => actualCircleCoefficient (fun theta => seq n (R, theta)) k) atTop
        (𝓝 (actualCircleCoefficient qL k)) :=
    actualCircleCoefficient_tendsto_of_L2_trace _ qL hseq hq htraceL k
  have hbound (n : ℕ) :
      (∑ k ∈ s, w k * ‖actualCircleCoefficient (fun theta => seq n (R, theta)) k‖ ^ 2) ≤
        2 * physicalCylinderEnergy ell R (R + 1) (seq n) := by
    have hp (r : ℝ) : seq n (r, 1) = seq n (r, 0) := by
      simpa only [zero_add] using (hsmooth n).2 r 0
    have hb := original_outer_finite_extension_bound ell R hell hR hsmall
      s (seq n) (hsmooth n).1 hp
    change actualModeJacobianEnergy ell 0 R
      (actualFiniteModesPlane ell s (inwardFourierProfiles ell R
        (fun k => actualRadialCoefficient (seq n) k R))) ≤ _ at hb
    rw [actualFiniteModesPlane_energy ell 0 R hell.ne' s _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)] at hb
    simp_rw [original_inward_mode_energy ell R hell.ne'] at hb
    exact hb
  have hsum : Tendsto (fun n => ∑ k ∈ s,
      w k * ‖actualCircleCoefficient (fun theta => seq n (R, theta)) k‖ ^ 2) atTop
        (𝓝 (∑ k ∈ s, w k * ‖actualCircleCoefficient qL k‖ ^ 2)) :=
    tendsto_finsetSum s (fun k _ => ((hcoeff k).norm.pow 2).const_mul (w k))
  have henergy := (original_outer_H1_physical_energy_tendsto ell R hell hR
    seq hsmooth f gx gy hx hy hconv).const_mul 2
  simp_rw [original_inward_mode_energy ell R hell.ne']
  exact le_of_tendsto_of_tendsto' hsum henergy hbound

theorem original_weak_trace_inward_energy_series (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    Summable (fun k : ℤ => physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (actualCircleCoefficient qL) k)) ∧
    (∑' k : ℤ, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (actualCircleCoefficient qL) k)) ≤
        2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1) := by
  have hnonneg (k : ℤ) : 0 ≤ physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (actualCircleCoefficient qL) k) := by
    unfold physicalModeEnergy
    apply intervalIntegral.integral_nonneg hR
    intro r _
    positivity
  have hbound := original_weak_trace_finite_inward_budget ell R hell hR hsmall f gx gy qL qR ht
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

end WP.V5.Stage1.FermiCollar
