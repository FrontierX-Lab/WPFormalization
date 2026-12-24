import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-! Geometric connectedness under an actual universally closed contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

/-- An actual closed map with geometrically connected fibres has connected
source over a connected target. -/
theorem actualConnectedSpace_of_closedGeometricallyConnected
    {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyConnected f] [ConnectedSpace Y]
    (h : IsClosedMap f) : ConnectedSpace X := by
  have hSurj : Function.Surjective f := f.surjective
  have hQ := h.isQuotientMap f.continuous hSurj
  have hC := hQ.isCoinducing.isConnected_preimage_of_isClosed f.isConnected_preimage_singleton
    (t := Set.univ) isClosed_univ isConnected_univ
  simpa [connectedSpace_iff_univ] using hC

/-- An actual universally closed contraction with geometrically connected
fibres preserves geometric connectedness of the original family. -/
theorem actualGeometricallyConnected_comp_of_universallyClosed
    {X Y Z : Scheme.{0}} (c : X ⟶ Y) (f : Y ⟶ Z)
    [UniversallyClosed c] [GeometricallyConnected c] [GeometricallyConnected f] :
    GeometricallyConnected (c ≫ f) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ v
  let T := pullback f v
  let X' := pullback c (pullback.fst f v)
  let c' := pullback.snd c (pullback.fst f v)
  let : ConnectedSpace T := GeometricallyConnected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback f v)
  let : ConnectedSpace X' := actualConnectedSpace_of_closedGeometricallyConnected c' c'.isClosedMap
  exact (pullbackRightPullbackFstIso f v c).hom.homeomorph.connectedSpace_iff.mp inferInstance

end WP.AlgebraicGeometry
