import Papers.WP.Proof.Local.FrameRight.Modular
import Papers.WP.Proof.Local.FrameRight.Quotient
import Papers.WP.Proof.Local.FrameHaar.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Function
open scoped ENNReal
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Right-translate the ACTUAL fixed Dirichlet frame domain. -/
theorem right_domain_preimage_fundamental (Γ : SurfaceGroup) (h : PSL2) :
    IsFundamentalDomain (Deck Γ)
      ((fun x : PSL2 => x*h) ⁻¹' frameFundamentalSet Γ) modelFrameHaar := by
  let FH := FrameHaar.fixedFrameHaarGeometry
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let := psl_haar_isMulRightInvariant modelFrameHaar
  apply (FH.fundamental Γ).preimage_of_equiv
    (measurePreserving_mul_right modelFrameHaar h).quasiMeasurePreserving
    (Equiv.refl (Deck Γ)).bijective
  intro a x
  change ((a : PSL2)*x)*h=(a : PSL2)*(x*h)
  exact mul_assoc _ _ _

/-- Literal unnormalized frame law, with no finite-area restriction. -/
theorem frame_lintegral_right (Γ : SurfaceGroup) (h : PSL2)
    (f : FrameBundle Γ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, f (frameRight Γ h fr) ∂frameMeasure Γ)=∫⁻ fr, f fr ∂frameMeasure Γ := by
  let FH := FrameHaar.fixedFrameHaarGeometry
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let := psl_haar_isMulRightInvariant modelFrameHaar
  let : SMulInvariantMeasure (Deck Γ) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  have hInv (a : Deck Γ) (x : PSL2) :
      f (frameRight Γ h (frameProjection Γ (a • x))) =
        f (frameRight Γ h (frameProjection Γ x)) := by
    apply congrArg (fun fr => f (frameRight Γ h fr))
    apply Quotient.sound
    exact MulAction.mem_orbit_iff.mpr ⟨a,rfl⟩
  calc
    _ = ∫⁻ x in frameFundamentalSet Γ,
        f (frameRight Γ h (frameProjection Γ x)) ∂modelFrameHaar := by
      rw [frameMeasure_eq_restricted_modelHaar]
      exact lintegral_map (hf.comp (measurable_frameRight Γ h))
        (continuous_frameProjection Γ).measurable
    _ = ∫⁻ x in (fun x : PSL2 => x*h) ⁻¹' frameFundamentalSet Γ,
        f (frameRight Γ h (frameProjection Γ x)) ∂modelFrameHaar :=
      (FH.fundamental Γ).setLIntegral_eq (right_domain_preimage_fundamental Γ h) _ hInv
    _ = ∫⁻ x in frameFundamentalSet Γ, f (frameProjection Γ x) ∂modelFrameHaar := by
      simp only [frameRight_projection]
      exact (measurePreserving_mul_right modelFrameHaar h).setLIntegral_comp_preimage
        (measurableSet_frameFundamentalSet Γ) (hf.comp (continuous_frameProjection Γ).measurable)
    _ = _ := by
      rw [frameMeasure_eq_restricted_modelHaar]
      exact (lintegral_map hf (continuous_frameProjection Γ).measurable).symm

/-- True right Haar action on the existing topological frame quotient. -/
theorem actual_frameRight_measurePreserving (Γ : SurfaceGroup) (h : PSL2) :
    MeasurePreserving (frameRight Γ h) (frameMeasure Γ) (frameMeasure Γ) := by
  refine ⟨measurable_frameRight Γ h, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_frameRight Γ h)]
  exact frame_lintegral_right Γ h f hf

theorem actual_normalized_frameRight_measurePreserving (Γ : SurfaceGroup) (h : PSL2) :
    MeasurePreserving (frameRight Γ h) (normalizedFrameMeasure Γ) (normalizedFrameMeasure Γ) := by
  refine ⟨measurable_frameRight Γ h, ?_⟩
  rw [normalizedFrameMeasure,Measure.map_smul _ (measurable_frameRight Γ h).aemeasurable,
    (actual_frameRight_measurePreserving Γ h).map_eq]

end WP.V5.Local.FrameRight
