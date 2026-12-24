import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Geometric reducedness on two actual composable families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- Flat geometrically reduced fibres over a geometrically reduced locally
finite type family remain geometrically reduced in the actual composite. -/
theorem actualGeometricallyReduced_comp_of_flat_left
    {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat f] [GeometricallyReduced f] [GeometricallyReduced g] [LocallyOfFiniteType g] :
    GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ v
  let T := pullback g v
  let U := pullback f (pullback.fst g v)
  let f' := pullback.snd f (pullback.fst g v)
  let : AlgebraicGeometry.IsReduced T :=
    GeometricallyReduced.geometrically_isReduced v _ _ (IsPullback.of_hasPullback g v)
  let : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g v)
  let : AlgebraicGeometry.IsReduced U :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f'
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g v f).inv

end WP.AlgebraicGeometry
