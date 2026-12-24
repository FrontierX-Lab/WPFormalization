import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionStructureNoetherianCech
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionCartierLineCechLift
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalTrinionMarkedIsoOfSections

/-! The whole original stable trinion is the marked relative projective
line over every Noetherian local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks

/-- On an arbitrary Noetherian local base, the true original stable
trinion is isomorphic to the relative projective line with its ordered marks. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_noetherian
    (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) :=
  exists_actualTrinion_markedRelativeLineIso_of_residueSections F K ρ
    (actualTrinionPositiveDivisorSection_surjective_of_structurePositiveExact F
      (fun _ U hCover hAff =>
        actualTrinion_structureCech_positiveExact_of_noetherian F U hCover hAff))

end WP.AlgebraicGeometry.MarkedCurves
