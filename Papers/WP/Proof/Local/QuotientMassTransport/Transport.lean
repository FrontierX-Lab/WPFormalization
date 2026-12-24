import Papers.WP.Proof.Local.QuotientMassTransport.AreaIntegral
import Papers.WP.Proof.External.Classical.IRSFrameTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.QuotientMassTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements

/-- OWN actual quotient-area mass transport for represented doubly-pointed
Borel tests. Both marked points and FULL physical area are genuinely
transported. This is not a claim about an undeclared doubly-pointed class
sigma, nor a new external manifold MTP axiom. -/
theorem actual_quotient_mass_transport (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hInv : ∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    (∫⁻ Γ, ∫⁻ q, m Γ (root Γ) q ∂area Γ ∂η)=
      ∫⁻ Γ, ∫⁻ q, m Γ q (root Γ) ∂area Γ ∂η := by
  have hSwap := measurable_swapped_pair_pullback C m hm hB
  have hL (Γ : SurfaceGroup) : (∫⁻ q, m Γ (root Γ) q ∂area Γ)=
      ∫⁻ z in dirichletDomain Γ, m Γ (root Γ) (projection Γ z) ∂volume :=
    lintegral_actual_area Γ _ (measurable_quotient_of_pullback C Γ _
      (hB.comp (measurable_const.prodMk measurable_id)))
  have hR (Γ : SurfaceGroup) : (∫⁻ q, m Γ q (root Γ) ∂area Γ)=
      ∫⁻ z in dirichletDomain Γ, m Γ (projection Γ z) (root Γ) ∂volume :=
    lintegral_actual_area Γ _ (measurable_quotient_of_pullback C Γ _
      (hSwap.comp (measurable_const.prodMk measurable_id)))
  have he := FrameArea.area_transport_of_frame_target Classical.actual_irs_frame_transport
    η hη hInv (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2)) hB
    (by
      intro Γ a z
      change m Γ (root Γ) (projection Γ ((a : PSL2) • z))=m Γ (root Γ) (projection Γ z)
      exact congrArg (m Γ (root Γ)) (projection_smul Γ a z))
    (by
      intro Γ k hk z
      exact pair_test_root_fixing C m hm Γ k hk z)
  calc
    _ = ∫⁻ Γ, ∫⁻ z in dirichletDomain Γ,
        m Γ (root Γ) (projection Γ z) ∂volume ∂η := lintegral_congr hL
    _ = ∫⁻ Γ, ∫⁻ z in dirichletDomain Γ,
        m (reframedSurface Γ (FrameArea.uprightFrame z))
          (root (reframedSurface Γ (FrameArea.uprightFrame z)))
          (projection (reframedSurface Γ (FrameArea.uprightFrame z))
            ((FrameArea.uprightFrame z)⁻¹ • UpperHalfPlane.I)) ∂volume ∂η := he
    _ = ∫⁻ Γ, ∫⁻ z in dirichletDomain Γ,
        m Γ (projection Γ z) (root Γ) ∂volume ∂η :=
      lintegral_congr (fun Γ => lintegral_congr (fun z => pair_test_swap_upright C m hm Γ z))
    _ = _ := (lintegral_congr hR).symm

end WP.V5.Local.QuotientMassTransport
