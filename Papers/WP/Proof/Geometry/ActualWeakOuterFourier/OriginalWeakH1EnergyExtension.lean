import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalWeakH1Completion
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PhysicalH1TraceBound

/-! The inward recovery of the ORIGINAL arbitrary H1 trace has energy at
most twice the original outer energy. Matching-trace weak gluing therefore
gives the full local extension with factor three and unchanged outer values. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem original_weak_outer_H1_extension_energy (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    ∃ u dx dy : Plane → ℂ, ∃ q0 : ℝ → ℂ,
      hasCylinderH1Traces 0 R u dx dy q0 qL ∧
      Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure 0 R) ∧
      (∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂modeCellMeasure 0 R) ≤
        2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1) := by
  obtain ⟨u, dx, dy, q0, hinner, hconv⟩ :=
    original_weak_outer_H1_extension ell R hell hR hsmall f gx gy qL qR ht
  have hb (n : ℕ) :
      physicalCylinderEnergy ell 0 R (originalInwardSequence ell R (fun p => qL p.2) n) ≤
        2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1) := by
    have hcoeff : (fun k => actualRadialCoefficient (fun p => qL p.2) k R) =
        actualCircleCoefficient qL := rfl
    unfold originalInwardSequence
    rw [hcoeff]
    rw [finite_modes_physical_energy _ _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)]
    exact original_weak_trace_finite_inward_budget ell R hell hR.le hsmall
      f gx gy qL qR ht (symmetricModeCutoff n)
  have hweak := H1_limit_physical_energy_bound ell 0 R _ hell hR.le
    (originalInwardSequence ell R (fun p => qL p.2))
    (originalInwardSequence_smooth ell R hell.ne' (fun p => qL p.2)) u dx dy hconv hb
  have hr := hinner
  rcases hr with ⟨_, _, _, _, _, hx, hy, _, _, _⟩
  have hDmeas : AEStronglyMeasurable (cylinderWeakPhysicalDensity ell dx dy)
      (modeCellMeasure 0 R) :=
    ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).aestronglyMeasurable.mul
      (hx.aestronglyMeasurable.norm.pow 2)).add
        (((continuous_conformal_density ell hell.ne').comp continuous_fst).aestronglyMeasurable.mul
          (hy.aestronglyMeasurable.norm.pow 2))
  have hnonneg : 0 ≤ᵐ[modeCellMeasure 0 R] cylinderWeakPhysicalDensity ell dx dy :=
    Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell dx dy)
  have hI : Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure 0 R) :=
    (lintegral_ofReal_ne_top_iff_integrable hDmeas hnonneg).mp
      (ne_of_lt (lt_of_le_of_lt hweak ENNReal.ofReal_lt_top))
  have hB : 0 ≤ 2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p
      ∂modeCellMeasure R (R + 1) :=
    mul_nonneg (by norm_num) (integral_nonneg (cylinderWeakPhysicalDensity_nonneg ell hell gx gy))
  refine ⟨u, dx, dy, q0, hinner, hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hDmeas]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hweak
  simpa only [ENNReal.toReal_ofReal hB] using hreal

theorem original_weak_outer_H1_glued_extension (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    ∃ u dx dy : Plane → ℂ,
      WeakGradientOn (openCylinder 0 (R + 1)) u dx dy ∧
      cylinderPeriodic u ∧ MemLp u 2 (modeCellMeasure 0 (R + 1)) ∧
      (∀ p : Plane, R < p.1 → u p = f p) ∧
      Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure 0 (R + 1)) ∧
      (∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂modeCellMeasure 0 (R + 1)) ≤
        3 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1) := by
  obtain ⟨v, vx, vy, q0, hinner, hI, hE⟩ :=
    original_weak_outer_H1_extension_energy ell R hell hR hsmall f gx gy qL qR ht
  have hweak := ApprovedClassical.cylinder_h1_completion_gluing.2 0 R (R + 1)
    hR (by linarith) v vx vy f gx gy q0 qL qL qR hinner ht (EventuallyEq.refl _ _)
  have hi := hinner
  rcases hi with ⟨_, hpv, _, _, hv, _, _, _, _, _⟩
  have ho := ht
  rcases ho with ⟨_, hpf, _, _, hf, hx, hy, _, _, _⟩
  have hmass := cylinderGlue_memLp 0 R (R + 1) hR.le (by linarith) v f hv hf
  let dx := cylinderGlue R vx gx
  let dy := cylinderGlue R vy gy
  have hdL : cylinderWeakPhysicalDensity ell dx dy =ᵐ[modeCellMeasure 0 R]
      cylinderWeakPhysicalDensity ell vx vy := by
    filter_upwards [cylinderGlue_ae_left 0 R vx gx,
      cylinderGlue_ae_left 0 R vy gy] with p hxp hyp
    simp only [cylinderWeakPhysicalDensity, dx, dy, hxp, hyp]
  have hdR : cylinderWeakPhysicalDensity ell dx dy =ᵐ[modeCellMeasure R (R + 1)]
      cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [cylinderGlue_ae_right R (R + 1) vx gx,
      cylinderGlue_ae_right R (R + 1) vy gy] with p hxp hyp
    simp only [cylinderWeakPhysicalDensity, dx, dy, hxp, hyp]
  have hIL := hI.congr hdL.symm
  have hIR : Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure R (R + 1)) :=
    (cylinder_H1_physical_energy_integrable ell R hell hR.le gx gy hx hy).congr hdR.symm
  refine ⟨cylinderGlue R v f, dx, dy, hweak, ?_, hmass, ?_, ?_, ?_⟩
  · intro r theta
    unfold cylinderGlue
    split_ifs <;> simp only [hpv r theta, hpf r theta]
  · intro p hpr
    exact ite_eq_right (not_le.mpr hpr)
  · rw [modeCellMeasure_split 0 R (R + 1) hR.le (by linarith)]
    exact hIL.add_measure hIR
  · rw [modeCellMeasure_split 0 R (R + 1) hR.le (by linarith),
      integral_add_measure hIL hIR, integral_congr_ae hdL, integral_congr_ae hdR]
    linarith

end WP.V5.Stage1.FermiCollar
