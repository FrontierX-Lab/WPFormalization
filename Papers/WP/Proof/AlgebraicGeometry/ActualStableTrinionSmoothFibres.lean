import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionClassification

/-! The original stable trinion has its actual marked geometric fibres
over every field and is smooth over the entire base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Over any field-valued point of any complex base, the original stable
trinion has the unique normalized isomorphism to the original marked line. -/
@[instance_reducible] def actualStableTrinionFibre_markedIso_unique {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3)
    (K : Type) [Field K] (z : Spec (CommRingCat.of K) ⟶ S) :
    Unique (MarkedFamilyIso (pullback.snd F.prestable.projection z) (lineStructureMorphism K)
      (WP.Geometry.ComponentStability.fibreMarks F.prestable K z) (specialPoint K)) :=
  actualGenusZeroTrinionFibre_markedIso_unique
    ⟨F.prestable, actualStableTrinion_geometricComponentStable y F⟩ K z

/-- The actual stable trinion is smooth over the whole original complex base. -/
theorem actualStableTrinionFamily_smooth {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    Smooth F.prestable.projection :=
  actualGenusZeroTrinionFamily_smooth
    ⟨F.prestable, actualStableTrinion_geometricComponentStable y F⟩

end WP.AlgebraicGeometry.MarkedCurves
