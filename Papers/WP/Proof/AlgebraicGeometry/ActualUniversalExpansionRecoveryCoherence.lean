import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionComparisonPullback

/-! Canonical recovery commutes with recomputing stabilization after a change of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev p := F.prestable.projection
local notation "q" => actualForgetOnlyMarkCanonicalAffineGluedProjection ground (A F s) h
local notation "m" => actualForgetOnlyMarkContractedSection ground (A F s) h
local notation "hm" => actualForgetOnlyMarkContractedSection_over ground (A F s) h

variable {T : Scheme.{0}} (y : T ⟶ S)

local notation "D" => actualForgetOnlyMarkPulledComparison ground (A F s) h y
local notation "C" => actualUniversalExpansionBaseChange F s hs y
local notation "M" => actualContractionBaseChangedMark q m hm y
local notation "N" => actualContractionBaseChangedMark (p F) s hs y

private abbrev E :=
  (actualUniversalExpansionComparison_existsUnique ground F s hs h).exists.choose

private abbrev J := actualUniversalExpansionComparisonPullback ground F s hs h (E ground F s hs h)
  (actualUniversalExpansionComparison_existsUnique ground F s hs h).exists.choose_spec y

/-- The comparison over the original family yields a comparison on every test
scheme with no flatness, finiteness or reducedness assumption on the test. -/
theorem actualUniversalExpansionRecovery_pullback :
    D ≫ (J ground F s hs h y).hom = C ∧
      (J ground F s hs h y).hom ≫ pullback.snd (p F) y = pullback.snd q y ∧
      M ≫ (J ground F s hs h y).hom = N ∧
      (J ground F s hs h y).hom ≫ pullback.fst (p F) y =
        pullback.fst q y ≫ (E ground F s hs h).hom :=
  actualUniversalExpansionComparisonPullback_spec ground F s hs h (E ground F s hs h)
    (actualUniversalExpansionComparison_existsUnique ground F s hs h).exists.choose_spec y

variable [IsLocallyNoetherian T]

private abbrev B := cartesianStableFamily (A F s) y
local notation "Z" => actualForgetOnlyMarkCanonicalAffineGlued (y ≫ ground) (B F s y) h
local notation "b" => actualForgetOnlyMarkCanonicalAffineGluedComparison (y ≫ ground) (B F s y) h
local notation "r" => actualForgetOnlyMarkCanonicalAffineGluedProjection (y ≫ ground) (B F s y) h
local notation "t" => actualForgetOnlyMarkContractedSection (y ≫ ground) (B F s y) h

/-- Recomputing the stabilization preserves the original section on every
locally Noetherian test, uniquely. -/
theorem actualUniversalExpansionRecovery_recomputed :
    ∃! u : Z ≅ pullback (p F) y,
      b ≫ u.hom = C ∧ u.hom ≫ pullback.snd (p F) y = r ∧ t ≫ u.hom = N :=
  actualUniversalExpansionComparisonRecomputed_existsUnique ground F s hs h (E ground F s hs h)
    (actualUniversalExpansionComparison_existsUnique ground F s hs h).exists.choose_spec y

set_option maxRecDepth 5200 in
set_option maxHeartbeats 3200000 in
-- Cancel the actual base change comparison between the two canonical images.
/-- Any comparison compatible with the contraction agrees with the pulled
comparison after the canonical change of base isomorphism. -/
theorem actualUniversalExpansionRecovery_coherent (f : Z ⟶ pullback (p F) y) (hf : b ≫ f = C) :
    f = (actualForgetOnlyMarkGluedBaseChange ground (A F s) h y).hom ≫
      (J ground F s hs h y).hom := by
  let i := actualForgetOnlyMarkGluedBaseChange ground (A F s) h y
  have hi : b ≫ i.hom = D := actualForgetOnlyMarkGluedBaseChange_comparison ground (A F s) h y
  have he : D ≫ i.inv ≫ f = C := by rw [← hi, Category.assoc, Iso.hom_inv_id_assoc, hf]
  have hr : i.inv ≫ f = (J ground F s hs h y).hom :=
    actualUniversalExpansionComparisonPullback_unique ground F s hs h (E ground F s hs h)
      (actualUniversalExpansionComparison_existsUnique ground F s hs h).exists.choose_spec y _ he
  exact (i.hom_inv_id_assoc f).symm.trans (congrArg (fun k => i.hom ≫ k) hr)

end WP.AlgebraicGeometry.MarkedCurves
