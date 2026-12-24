import Papers.WP.Proof.Local.FrameConjugacy.Quotient
import Papers.WP.Proof.Local.FrameHaar.Geometry

/-! Actual quotient-frame transport, including infinite total frame mass.
Only the existing fixed-coordinate Haar leaf and proved Dirichlet FD geometry
are consumed. No new classical theorem, gauge field or statistical premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Function
open scoped ENNReal
namespace WP.V5.Local.FrameConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
variable (FH : FixedFrameHaarGeometry) (Gamma Delta : SurfaceGroup) (q : PSL2)
  (hgroup : Gamma.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.group)
include FH hgroup

/-- Pull back the target's ACTUAL Dirichlet frame domain through left q.
It is a genuine source-group FD; equality of the two chosen domains is not assumed. -/
theorem target_domain_preimage_fundamental :
    IsFundamentalDomain (Deck Gamma)
      ((fun x : PSL2 => q*x) ⁻¹' frameFundamentalSet Delta) modelFrameHaar := by
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  apply (FH.fundamental Delta).preimage_of_equiv
    (measurePreserving_mul_left modelFrameHaar q).quasiMeasurePreserving
    (deckEquiv Gamma Delta q hgroup).symm.bijective
  intro a x
  change q*(( (deckEquiv Gamma Delta q hgroup).symm a : PSL2)*x) = (a : PSL2)*(q*x)
  rw [←mul_assoc,deckEquiv_symm_mul]
  exact mul_assoc _ _ _

/-- Exact nonnegative integral transport on the literal unnormalized frame laws. -/
theorem frame_lintegral_conjugacy (f : FrameBundle Delta → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, f (frameMap Gamma Delta q hgroup fr) ∂frameMeasure Gamma) =
      ∫⁻ fr, f fr ∂frameMeasure Delta := by
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let : SMulInvariantMeasure (Deck Gamma) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  have hInv (a : Deck Gamma) (x : PSL2) :
      f (frameMap Gamma Delta q hgroup (frameProjection Gamma (a • x))) =
        f (frameMap Gamma Delta q hgroup (frameProjection Gamma x)) := by
    apply congrArg (fun fr => f (frameMap Gamma Delta q hgroup fr))
    apply Quotient.sound
    exact MulAction.mem_orbit_iff.mpr ⟨a,rfl⟩
  calc
    _ = ∫⁻ x in frameFundamentalSet Gamma,
        f (frameMap Gamma Delta q hgroup (frameProjection Gamma x)) ∂modelFrameHaar := by
      rw [frameMeasure_eq_restricted_modelHaar]
      exact lintegral_map (hf.comp (measurable_frameMap Gamma Delta q hgroup))
        (continuous_frameProjection Gamma).measurable
    _ = ∫⁻ x in (fun x : PSL2 => q*x) ⁻¹' frameFundamentalSet Delta,
        f (frameMap Gamma Delta q hgroup (frameProjection Gamma x)) ∂modelFrameHaar :=
      (FH.fundamental Gamma).setLIntegral_eq
        (target_domain_preimage_fundamental FH Gamma Delta q hgroup) _ hInv
    _ = ∫⁻ x in frameFundamentalSet Delta, f (frameProjection Delta x) ∂modelFrameHaar := by
      simp only [frameMap_projection]
      exact (measurePreserving_mul_left modelFrameHaar q).setLIntegral_comp_preimage
        (measurableSet_frameFundamentalSet Delta) (hf.comp (continuous_frameProjection Delta).measurable)
    _ = _ := by
      rw [frameMeasure_eq_restricted_modelHaar]
      exact (lintegral_map hf (continuous_frameProjection Delta).measurable).symm

theorem frameMap_measurePreserving :
    MeasurePreserving (frameMap Gamma Delta q hgroup) (frameMeasure Gamma) (frameMeasure Delta) := by
  refine ⟨measurable_frameMap Gamma Delta q hgroup, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_frameMap Gamma Delta q hgroup)]
  exact frame_lintegral_conjugacy FH Gamma Delta q hgroup f hf

omit FH in
/-- Whole actual statement: its fixed Haar geometry is produced internally.
There is no finite-area restriction and no freely chosen replacement measure. -/
theorem actual_frameMap_measurePreserving :
    MeasurePreserving (frameMap Gamma Delta q hgroup) (frameMeasure Gamma) (frameMeasure Delta) :=
  frameMap_measurePreserving WP.V5.Local.FrameHaar.fixedFrameHaarGeometry Gamma Delta q hgroup

end WP.V5.Local.FrameConjugacy
