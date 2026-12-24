import Papers.WP.Proof.Geometry.ActualWeakInwardReflection.RadialPhysicalEnergyReflection
import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.OriginalGradientH1Trace

/-! The actual negative inward side receives the SAME arbitrary weak-H1
extension with full physical energy factor three. Radial reflection only
transports the original function; no orientation or parameter is discarded. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem original_negative_weak_H1_glued_extension (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 < R) (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces (-(R + 1)) (-R) f gx gy qL qR) :
    ∃ u dx dy : Plane → ℂ,
      WeakGradientOn (openCylinder (-(R + 1)) 0) u dx dy ∧
      cylinderPeriodic u ∧ MemLp u 2 (modeCellMeasure (-(R + 1)) 0) ∧
      (∀ p : Plane, p.1 < -R → u p = f p) ∧
      Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure (-(R + 1)) 0) ∧
      (∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂modeCellMeasure (-(R + 1)) 0) ≤
        3 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure (-(R + 1)) (-R) := by
  let F := f ∘ radialReflection
  let Gx := fun p => -gx (radialReflection p)
  let Gy := gy ∘ radialReflection
  rcases ht with ⟨hw, hpf, hpx, hpy, hf, hx, hy, _hqL, _hqR, _hseq⟩
  have hW : WeakGradientOn (openCylinder R (R + 1)) F Gx Gy := by
    simpa only [neg_neg] using radialReflection_weakGradient (-(R + 1)) (-R) f gx gy hw
  have hFp : cylinderPeriodic F := radialReflection_periodic f hpf
  have hXp : cylinderPeriodic Gx := fun r theta => congrArg Neg.neg (hpx (-r) theta)
  have hYp : cylinderPeriodic Gy := radialReflection_periodic gy hpy
  have hF : MemLp F 2 (modeCellMeasure R (R + 1)) := by
    simpa only [neg_neg] using radialReflection_memLp (-(R + 1)) (-R) f hf
  have hX : MemLp Gx 2 (modeCellMeasure R (R + 1)) := by
    have h := (radialReflection_memLp (-(R + 1)) (-R) gx hx).neg
    simp only [neg_neg] at h
    refine (memLp_congr_ae (Filter.Eventually.of_forall (fun p => ?_))).mp h
    rfl
  have hY : MemLp Gy 2 (modeCellMeasure R (R + 1)) := by
    simpa only [neg_neg] using radialReflection_memLp (-(R + 1)) (-R) gy hy
  obtain ⟨tL, tR, hT⟩ := ApprovedClassical.cylinder_h1_density R (R + 1) (by linarith)
    F Gx Gy hW hFp hXp hYp hF hX hY
  obtain ⟨v, vx, vy, hv, hpv, hmass, hsame, hIv, hEv⟩ :=
    original_weak_outer_H1_glued_extension ell R hell hR hsmall F Gx Gy tL tR hT
  have hIpos := cylinder_H1_physical_energy_integrable ell R hell hR.le Gx Gy hX hY
  have hIneg := radialReflection_physical_energy_integral ell R (R + 1) Gx Gy hIpos
  have hback : cylinderWeakPhysicalDensity ell (fun p => -Gx (radialReflection p))
      (Gy ∘ radialReflection) = cylinderWeakPhysicalDensity ell gx gy := by
    funext p
    simp only [Gx, Gy, Function.comp_def, radialReflection_involution, neg_neg]
  rw [hback] at hIneg
  have hIout : (∫ p, cylinderWeakPhysicalDensity ell Gx Gy p ∂modeCellMeasure R (R + 1)) =
      ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure (-(R + 1)) (-R) :=
    hIneg.2.symm
  have hnew := radialReflection_physical_energy_integral ell 0 (R + 1) vx vy hIv
  refine ⟨v ∘ radialReflection, (fun p => -vx (radialReflection p)), vy ∘ radialReflection,
    ?_, radialReflection_periodic v hpv, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_zero] using radialReflection_weakGradient 0 (R + 1) v vx vy hv
  · simpa only [neg_zero] using radialReflection_memLp 0 (R + 1) v hmass
  · intro p hp
    have h := hsame (radialReflection p) (by change R < -p.1; linarith)
    simpa only [F, Function.comp_apply, radialReflection_involution] using h
  · simpa only [neg_zero] using hnew.1
  · have he := hnew.2
    simp only [neg_zero] at he
    rw [he, ← hIout]
    exact hEv

end WP.V5.Stage1.FermiCollar
