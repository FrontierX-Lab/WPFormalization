import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianTrinionLocalMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableFamilyCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionEvaluationLocalToGlobal

/-! Lift the normalized finite marked value pair to an actual original
Cartier section over an arbitrary Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F

set_option maxHeartbeats 90000 in
-- The actual structure Čech complex on each local family supplies both finite marked sections.
/-- A whole original Cartier section with finite marked values zero and one
exists over every Noetherian affine base. -/
theorem actualTrinionFiniteMarkEvaluation_normalized_lifts_of_noetherian :
    (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation (A F)) := by
  apply actualTrinionFiniteMarkEvaluation_pair_lifts_of_maximal_localizations
  intro P hP
  let R' := Localization.AtPrime P
  let u := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let C := cartesianRationalStableFamily F u
  have hLocal : (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation (A C)) :=
    actualTrinionFiniteMarkEvaluation_normalized_lifts_of_local_noetherian C
  have hCart : A C = cartesianStableFamily (A F) u := rfl
  rw [hCart] at hLocal
  have hMap : Prod.map (algebraMap R R') (algebraMap R R') ((0 : R), 1) = ((0 : R'), 1) :=
    Prod.ext (map_zero (algebraMap R R')) (map_one (algebraMap R R'))
  rw [hMap]
  exact hLocal

end WP.AlgebraicGeometry.MarkedCurves
