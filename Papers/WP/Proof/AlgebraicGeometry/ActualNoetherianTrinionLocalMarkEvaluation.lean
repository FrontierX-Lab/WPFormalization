import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionNormalizedMarkEvaluationFromSection
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionStructureNoetherianCech
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionCartierLineCechLift
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueFiniteChartMorphism

/-! Lift the ordered normalized marked pair on a local Noetherian affine
base using the actual ordered Čech complex and Cartier section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F

/-- The pair zero and one lifts to an original Cartier section over the
local Noetherian affine base. -/
theorem actualTrinionFiniteMarkEvaluation_normalized_lifts_of_local_noetherian :
    (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation (A F)) :=
  actualTrinionFiniteMarkEvaluation_normalized_lifts_of_unitSections (A F)
    (exists_actualTrinion_normalizedSection_of_residueSections F
      (actualTrinionPositiveDivisorSection_surjective_of_structurePositiveExact F
        (fun _ U hU hAff => actualTrinion_structureCech_positiveExact_of_noetherian F U hU hAff)))

end WP.AlgebraicGeometry.MarkedCurves
