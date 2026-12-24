import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.FiniteCutPantsChart

/-! Exact boundary-aware reduction, NOT an inhabitant of the remaining
standard-pants chart target and NOT a FullFilling conclusion. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativePantsBoundaryProof
open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

theorem hasPantsTopology_iff_retainedChart (B : BorderedGeometry.{u,v})
    (physical : StandardPantsBoundaryComponent) (E : B.surface.Point ≃ₜ RetainedPants physical)
    (hboundary : ∀ p, p ∈ intrinsicBoundary B ↔ (E p).val ∈ StandardPantsBoundary) :
    HasPantsTopology B ↔ RetainedPantsBoundaryChart physical := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨E.symm.trans e,?_⟩
    intro p
    have hp := hboundary (E.symm p)
    rw [E.apply_symm_apply] at hp
    exact hp.symm.trans (he (E.symm p))
  · rintro ⟨e,he⟩
    refine ⟨E.trans e,?_⟩
    intro p
    exact (hboundary p).trans (he (E p))

end WP.V5.Spectral.NativePantsBoundaryProof
