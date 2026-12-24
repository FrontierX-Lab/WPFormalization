import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleExpansionFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricallyReducedComposition

/-! The actual relative expansion on a node chart has reduced field fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u w : B)

local instance reducedEtaleOriginalRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- Geometric reducedness of the original standard node expansion pulled back
on its actual étale curve chart, over its original affine parameter base. -/
theorem expandedEtaleChart_projection_geometricallyReduced
    {C : Scheme.{0}} (e : C ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Etale e] :
    GeometricallyReduced (expandedEtaleChart_projection u w e) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ t
  rw [← Spec.map_preimage t]
  exact atWorstNodal_isReduced _ (expandedEtaleChart_fieldFibre_atWorstNodal u w e (Spec.preimage t).hom)

/-- The same actual source remains geometrically reduced when viewed over an
étale neighbourhood's original base. -/
theorem expandedEtaleChart_projection_comp_etale_geometricallyReduced
    {C Y : Scheme.{0}} (e : C ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Etale e]
    (v : Spec (CommRingCat.of B) ⟶ Y) [Etale v] :
    GeometricallyReduced (expandedEtaleChart_projection u w e ≫ v) := by
  let : GeometricallyReduced (expandedEtaleChart_projection u w e) :=
    expandedEtaleChart_projection_geometricallyReduced u w e
  let : Flat (expandedEtaleChart_projection u w e) := expandedEtaleChart_projection_flat u w e
  let : GeometricallyReduced v := actualEtale_geometricallyReduced v
  exact actualGeometricallyReduced_comp_of_flat_left _ _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
