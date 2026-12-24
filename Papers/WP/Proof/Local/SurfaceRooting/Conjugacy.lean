import Papers.WP.Proof.Local.SurfaceRooting.SurfaceLaw
import Papers.WP.Proof.Local.SupportFibreConjugacy.Configuration
import Papers.WP.Proof.Local.FrameConjugacy.Measure

/-! The full area-rooted group law depends only on the actual conjugacy
class of the surface subgroup. This allows measurable representatives
of the same marked or unmarked family to be used for the root kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups

namespace WP.V5.Local.SurfaceRooting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FrameConjugacy WP.V5.Local.SupportFibreConjugacy

private theorem surfaceFrameLaw_haar (Γ : CofiniteSurfaceGroup) :
    surfaceFrameLaw Γ = (area Γ.val univ)⁻¹ •
      ((modelFrameHaar.restrict (frameFundamentalSet Γ.val)).map (reframedSurface Γ.val)) := by
  let _ := rotationAngleLaw_isProbability
  have he : modelFrame ⁻¹' frameFundamentalSet Γ.val = dirichletDomain Γ.val ×ˢ univ := by
    ext p
    change (modelFrame p • UpperHalfPlane.I ∈ dirichletDomain Γ.val) ↔
      (p.1 ∈ dirichletDomain Γ.val ∧ p.2 ∈ (univ : Set ℝ))
    rw [modelFrame_smul_I]
    simp
  have hRead : Measurable (reframedSurface Γ.val) :=
    measurable_reframedSurface.comp (measurable_const.prodMk measurable_id)
  rw [surfaceFrameLaw,modelFrameHaar,Measure.restrict_map continuous_modelFrame.measurable
    (measurableSet_frameFundamentalSet Γ.val),he,← Measure.restrict_prod_eq_prod_univ,
    Measure.map_map hRead continuous_modelFrame.measurable]
  rfl

/-- Conjugate realizations of one surface have the same full subgroup
law under one actual uniform area-and-angle root. -/
theorem surfaceFrameLaw_conjugate (Γ Δ : CofiniteSurfaceGroup) (q : PSL2)
    (hq : Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group) :
    surfaceFrameLaw Γ = surfaceFrameLaw Δ := by
  let H := WP.V5.Local.FrameHaar.fixedFrameHaarGeometry
  let _ : Measure.IsHaarMeasure modelFrameHaar := H.haar
  let _ : SMulInvariantMeasure (Deck Γ.val) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  have hArea : area Γ.val univ = area Δ.val univ := by
    rw [← frameMeasure_univ Γ.val,← frameMeasure_univ Δ.val]
    simpa only [preimage_univ] using
      (actual_frameMap_measurePreserving Γ.val Δ.val q hq).measure_preimage
        (show MeasurableSet (univ : Set (FrameBundle Δ.val)) from MeasurableSet.univ).nullMeasurableSet
  have hRead (Γ₀ : SurfaceGroup) : Measurable (reframedSurface Γ₀) :=
    measurable_reframedSurface.comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [surfaceFrameLaw_haar Γ,surfaceFrameLaw_haar Δ,hArea,
    lintegral_smul_measure,lintegral_smul_measure,lintegral_map hf (hRead Γ.val),
    lintegral_map hf (hRead Δ.val)]
  congr 1
  calc
    (∫⁻ x in frameFundamentalSet Γ.val,f (reframedSurface Γ.val x) ∂modelFrameHaar) =
      ∫⁻ x in (fun x : PSL2 => q*x) ⁻¹' frameFundamentalSet Δ.val,
        f (reframedSurface Γ.val x) ∂modelFrameHaar :=
      (H.fundamental Γ.val).setLIntegral_eq
        (target_domain_preimage_fundamental H Γ.val Δ.val q hq) _
        (fun a x => congrArg f (reframedSurface_deck_mul Γ.val a x))
    _ = ∫⁻ x in frameFundamentalSet Δ.val,f (reframedSurface Δ.val x) ∂modelFrameHaar := by
      simp_rw [←reframedSurface_conjugacy Γ.val Δ.val q hq]
      exact (measurePreserving_mul_left modelFrameHaar q).setLIntegral_comp_preimage
        (measurableSet_frameFundamentalSet Δ.val) (hf.comp (hRead Δ.val))

/-- The actual root kernel is measurable whenever a measurable conjugate
representative of the same family is available. The originally chosen
representatives can vary by arbitrary pointwise conjugators. -/
theorem measurable_surfaceFrameLaw_of_conjugate_family
    {X : Type*} [MeasurableSpace X] (Γ Δ : X → CofiniteSurfaceGroup)
    (hΔ : Measurable Δ)
    (hConj : ∀ x, ∃ q : PSL2,
      (Γ x).val.val.group.map (MulAut.conj q).toMonoidHom = (Δ x).val.val.group) :
    Measurable (fun x => surfaceFrameLaw (Γ x)) := by
  have h : (fun x => surfaceFrameLaw (Γ x)) = (fun x => surfaceFrameLaw (Δ x)) := by
    funext x
    obtain ⟨q,hq⟩ := hConj x
    exact surfaceFrameLaw_conjugate (Γ x) (Δ x) q hq
  rw [h]
  exact measurable_surfaceFrameLaw.comp hΔ

end WP.V5.Local.SurfaceRooting
