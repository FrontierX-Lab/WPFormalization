import Papers.WP.Proof.Local.QuotientMassTransport.Tests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.QuotientMassTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements

/-- Borel descent through the actual quotient, in its ORIGINAL Borel sigma.
No measurable Quot.out or alternative coinduced target sigma is assumed. -/
theorem measurable_quotient_of_pullback (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (f : OrbitSurface Γ → ℝ≥0∞) (hf : Measurable (fun z : ℍ => f (projection Γ z))) :
    Measurable f := by
  let : T2Space (OrbitSurface Γ) := AreaRootedClasses.quotient_t2_of_geometry Γ (C.geometry Γ)
  let : MeasurableSpace.CountablySeparated (OrbitSurface Γ) := inferInstance
  exact (Measurable.measurable_comp_iff_of_surjective
    (measurable_projection Γ) (projection_surjective Γ)).mp hf

/-- The full actual quotient area is EXACTLY the original Dirichlet formula,
without normalization or a finite-area restriction. -/
theorem lintegral_actual_area (Γ : SurfaceGroup) (f : OrbitSurface Γ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ q, f q ∂area Γ)=∫⁻ z in dirichletDomain Γ, f (projection Γ z) ∂volume :=
  lintegral_map hf (measurable_projection Γ)

/-- Original two-point test integrals on the actual quotient are Borel in Γ. -/
theorem measurable_actual_left_integral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    Measurable (fun Γ => ∫⁻ q, m Γ (root Γ) q ∂area Γ) := by
  have he (Γ : SurfaceGroup) : (∫⁻ q, m Γ (root Γ) q ∂area Γ)=
      ∫⁻ z in dirichletDomain Γ, m Γ (root Γ) (projection Γ z) ∂volume :=
    lintegral_actual_area Γ _ (measurable_quotient_of_pullback C Γ _
      (hB.comp (measurable_const.prodMk measurable_id)))
  have hm := FrameArea.measurable_area_left_integral _ hB
  convert hm using 1
  exact funext he

/-- The reversed quotient integral is also Borel, derived from the same
forward Borel test and its actual two-point measured-isometry invariance. -/
theorem measurable_actual_right_integral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    Measurable (fun Γ => ∫⁻ q, m Γ q (root Γ) ∂area Γ) := by
  have hSwap := measurable_swapped_pair_pullback C m hm hB
  have he (Γ : SurfaceGroup) : (∫⁻ q, m Γ q (root Γ) ∂area Γ)=
      ∫⁻ z in dirichletDomain Γ, m Γ (projection Γ z) (root Γ) ∂volume :=
    lintegral_actual_area Γ _ (measurable_quotient_of_pullback C Γ _
      (hSwap.comp (measurable_const.prodMk measurable_id)))
  have hOuter := FrameArea.measurable_area_left_integral _ hSwap
  convert hOuter using 1
  exact funext he

end WP.V5.Local.QuotientMassTransport
