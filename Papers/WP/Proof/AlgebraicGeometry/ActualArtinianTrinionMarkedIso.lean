import Papers.WP.Proof.AlgebraicGeometry.ActualArtinianTrinionClosedSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionClosedFibreMorphismIso
import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentRelativeSchemeIso

/-! The whole original three-marked stable trinion is the relative
projective line over a nilpotent local base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks

set_option maxHeartbeats 1450000 in
-- The actual Cartesian closed fibre and its Cartier line comparisons unfold here.
/-- Over a local ring with nilpotent maximal ideal, the actual stable
trinion is isomorphic over the original base with all three marks fixed. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_nilpotentMaximalIdeal
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) := by
  obtain ⟨a,ha,hMarks,hC⟩ := exists_actualTrinion_markedRelativeLineMorphism_closedFibreIso F K ρ
    (actualTrinionPositiveDivisorSection_surjective_of_nilpotentMaximalIdeal F hNil)
  let : IsProper (a ≫ toBase K R ρ) := ha.symm ▸ (A F).prestable.proper
  let : Flat (a ≫ toBase K R ρ) := ha.symm ▸ (A F).prestable.flat
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsSeparated (toBase K R ρ) := by
    change IsSeparated (pullback.snd (lineStructureMorphism K) (basePoint K R ρ))
    infer_instance
  let : IsIso a := actualProperRelativeMap_isIso_of_nilpotent_closedFibre a _ hNil hC
  exact ⟨⟨asIso a,ha,hMarks⟩⟩

/-- Every actual Artinian local base has the whole original marked
relative projective-line isomorphism. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_artinian
    [IsArtinianRing R] (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) :=
  exists_actualTrinion_markedRelativeLineIso_of_nilpotentMaximalIdeal F
    ((isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance) K ρ

end WP.AlgebraicGeometry.MarkedCurves
