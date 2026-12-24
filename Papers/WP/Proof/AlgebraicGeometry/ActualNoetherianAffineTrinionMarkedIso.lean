import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianTrinionMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTrinionIsoOfFiniteRatios

/-! The original stable trinion is the whole marked relative projective
line over every Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)

/-- The entire original trinion, with its actual ordered marks, is
isomorphic over the arbitrary Noetherian affine base to the relative line. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_affine_noetherian
    (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    Nonempty (MarkedFamilyIso F.prestable.projection (toBase K R ρ) F.prestable.marks
      (originalRelativeMark K (basePoint K R ρ))) :=
  exists_actualTrinion_markedRelativeLineIso_of_finiteMarkRange F K ρ
    (actualTrinionFiniteMarkEvaluation_normalized_lifts_of_noetherian F)

end WP.AlgebraicGeometry.MarkedCurves
