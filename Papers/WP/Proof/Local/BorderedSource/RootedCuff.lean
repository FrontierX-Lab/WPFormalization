import Papers.WP.Proof.Critical.PantsClusterDomain
import Papers.WP.Proof.Critical.ShortConfigurationRecordingArcs

/-! The choice of a phase on the inherited cuff cannot change the physical
side or area selected by a simple interior cut. -/

set_option autoImplicit false

open Set

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (BoundaryRealization intrinsicInterior intrinsicBoundary curveParam)
open WP.Critical.ShortConfiguration (curveParam_lipschitz)
open WP.Critical.PantsCluster (intrinsic_interior_disjoint_boundary)

universe u v

/-- Cutting an interior curve leaves the entire inherited cuff on one
component. This identifies the original root side for every marking
and every choice of origin on that cuff. -/
theorem rooted_interiorCut_component_eq_on_cuff {B : BorderedGeometry.{u,v}}
    (R : BoundaryRealization B) (j : Fin B.boundaries) (γ : B.curves.Primitive)
    (hInt : B.curves.trace γ ⊆ intrinsicInterior B)
    {q q' : B.surface.Point}
    (hq : q ∈ B.curves.trace (R.curve j)) (hq' : q' ∈ B.curves.trace (R.curve j)) :
    connectedComponentIn (B.curves.trace γ)ᶜ q' =
      connectedComponentIn (B.curves.trace γ)ᶜ q := by
  have hConnected : IsPreconnected (B.curves.trace (R.curve j)) := by
    unfold PrimitiveGeometry.trace
    rw [←range_comp]
    exact isPreconnected_range (curveParam_lipschitz B (R.curve j)).continuous
  have hAvoid : B.curves.trace (R.curve j) ⊆ (B.curves.trace γ)ᶜ := by
    intro x hx hCurve
    have hBd : x ∈ intrinsicBoundary B := R.cover ▸ mem_iUnion.mpr ⟨j,hx⟩
    exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B) (hInt hCurve) hBd
  exact (connectedComponentIn_eq (hConnected.subset_connectedComponentIn hq hAvoid hq')).symm

end WP.V5.Local.BorderedSource
