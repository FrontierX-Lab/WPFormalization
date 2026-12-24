import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.RetainedStandardPants
import Papers.WP.Proof.Topology.RetainedPantsChart.RetainedDiskChart

/-! Boundary chart for the literal retained standard pair of pants.

The proof stretches the retained boundary inside its stock collar, caps
the original free sides in the sphere, and removes the other two cap
centers. Stereographic projection and the planar Jordan theorem produce a
closed disk chart, whose interior marks are moved to the frozen punctures.
-/
noncomputable section
set_option autoImplicit false
namespace WP.Topology.Classical
open WP.V5.Spectral.NativePantsBoundaryProof WP.External.PantsCluster

/-- The retained standard pants is the closed unit disk with two interior punctures. -/
theorem retained_standard_pants_boundary_chart :
    ∀ physical : StandardPantsBoundaryComponent,
      ∃ e : RetainedPants physical ≃ₜ TwicePuncturedDisk,
        ∀ p, p.val ∈ StandardPantsBoundary ↔ ‖(e p).val‖=1 := by
  exact WP.Topology.RetainedPantsChart.exists_retained_pants_disk_chart

end WP.Topology.Classical
