import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! Pull the unique comparison of the expansion and stabilization back to a test scheme.
The same comparison also identifies the canonical image recomputed on the test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem cancelDesc {X Y Z : Scheme.{0}} (a : X ⟶ Y)
    (hd : ∀ u : X ⟶ Z, (∀ x y, a x = a y → u x = u y) → ∃! v : Y ⟶ Z, a ≫ v = u)
    {f g : Y ⟶ Z} (h : a ≫ f = a ≫ g) : f = g := by
  obtain ⟨_, _, uniq⟩ := hd (a ≫ f) (fun _ _ e => congrArg f e)
  exact (uniq f rfl).trans (uniq g h.symm).symm

private theorem cancelGlued {S Z : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (b : S ⟶ Spec (CommRingCat.of ℂ)) (A : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)
    {f u : actualForgetOnlyMarkCanonicalAffineGlued b A h ⟶ Z}
    (hf : actualForgetOnlyMarkCanonicalAffineGluedComparison b A h ≫ f =
      actualForgetOnlyMarkCanonicalAffineGluedComparison b A h ≫ u) : f = u :=
  cancelDesc _ (actualForgetOnlyMarkCanonicalGlued_existsUnique_desc b A h) hf

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev p := F.prestable.projection
local notation "q" => actualForgetOnlyMarkCanonicalAffineGluedProjection ground (A F s) h
local notation "m" => actualForgetOnlyMarkContractedSection ground (A F s) h
local notation "hm" => actualForgetOnlyMarkContractedSection_over ground (A F s) h

variable (e : actualForgetOnlyMarkCanonicalAffineGlued ground (A F s) h ≅ F.prestable.curve)
    (he : actualForgetOnlyMarkCanonicalAffineGluedComparison ground (A F s) h ≫ e.hom =
        actualUniversalExpansionToOriginal F s ∧
      e.hom ≫ F.prestable.projection =
        actualForgetOnlyMarkCanonicalAffineGluedProjection ground (A F s) h ∧
      actualForgetOnlyMarkContractedSection ground (A F s) h ≫ e.hom = s)
    {T : Scheme.{0}} (y : T ⟶ S)

private def pointed : MarkedFamilyIso q (p F) (fun _ : Fin 1 => m) (fun _ => s) :=
  ⟨e, he.2.1, fun _ => he.2.2⟩

private def pulled := (pointed ground F s h e he).cartesian y (fun _ => hm) (fun _ => hs)

local notation "D" => actualForgetOnlyMarkPulledComparison ground (A F s) h y
local notation "C" => actualUniversalExpansionBaseChange F s hs y
local notation "M" => actualContractionBaseChangedMark q m hm y
local notation "N" => actualContractionBaseChangedMark (p F) s hs y

/-- The actual pullback of the comparison, using its single marked section. -/
def actualUniversalExpansionComparisonPullback : pullback q y ≅ pullback (p F) y :=
  (pulled ground F s hs h e he y).iso

local notation "E" => actualUniversalExpansionComparisonPullback ground F s hs h e he y

/-- The pulled isomorphism compares the contractions and preserves the projection,
the marked point and the map into the original curve. This holds over any test scheme. -/
theorem actualUniversalExpansionComparisonPullback_spec :
    D ≫ (E).hom = C ∧ (E).hom ≫ pullback.snd (p F) y = pullback.snd q y ∧
      M ≫ (E).hom = N ∧ (E).hom ≫ pullback.fst (p F) y = pullback.fst q y ≫ e.hom := by
  have h₁ : (E).hom ≫ pullback.fst (p F) y = pullback.fst q y ≫ e.hom :=
    (pointed ground F s h e he).cartesian_hom_fst y (fun _ => hm) (fun _ => hs)
  have h₂ : (E).hom ≫ pullback.snd (p F) y = pullback.snd q y :=
    (pulled ground F s hs h e he y).hom_over
  refine ⟨?_, h₂, (pulled ground F s hs h e he y).marks 0, h₁⟩
  apply pullback.hom_ext
  · rw [Category.assoc, h₁, ← Category.assoc, actualForgetOnlyMarkPulledComparison,
      pullback.lift_fst, Category.assoc, he.1, actualUniversalExpansionBaseChange,
      pullback.lift_fst]
  · rw [Category.assoc, h₂, actualForgetOnlyMarkPulledComparison, pullback.lift_snd,
      actualUniversalExpansionBaseChange, pullback.lift_snd]

variable [IsLocallyNoetherian T]

/-- Even among arbitrary arrows the pulled contraction equation determines the map. -/
theorem actualUniversalExpansionComparisonPullback_unique
    (f : pullback q y ⟶ pullback (p F) y) (hf : D ≫ f = C) : f = (E).hom := by
  have H := actualUniversalExpansionComparisonPullback_spec ground F s hs h e he y
  apply (cancel_epi (actualForgetOnlyMarkGluedBaseChange ground (A F s) h y).hom).mp
  apply cancelGlued (y ≫ ground) (cartesianStableFamily (A F s) y) h
  rw [← Category.assoc, ← Category.assoc, actualForgetOnlyMarkGluedBaseChange_comparison,
    hf, H.1]

include he in
/-- The two contractions pulled back along a locally Noetherian test have a unique
comparison isomorphism over that test carrying the original distinguished section. -/
theorem actualUniversalExpansionComparisonPullback_existsUnique :
    ∃! u : pullback q y ≅ pullback (p F) y,
      D ≫ u.hom = C ∧ u.hom ≫ pullback.snd (p F) y = pullback.snd q y ∧
        M ≫ u.hom = N := by
  obtain ⟨h₁, h₂, h₃, _⟩ :=
    actualUniversalExpansionComparisonPullback_spec ground F s hs h e he y
  refine ⟨E, ⟨h₁, h₂, h₃⟩, ?_⟩
  intro u hu
  exact Iso.ext (actualUniversalExpansionComparisonPullback_unique ground F s hs h e he y
    u.hom hu.1)

private abbrev B := cartesianStableFamily (A F s) y
local notation "Z" => actualForgetOnlyMarkCanonicalAffineGlued (y ≫ ground) (B F s y) h
local notation "b" => actualForgetOnlyMarkCanonicalAffineGluedComparison (y ≫ ground) (B F s y) h
local notation "r" => actualForgetOnlyMarkCanonicalAffineGluedProjection (y ≫ ground) (B F s y) h
local notation "t" => actualForgetOnlyMarkContractedSection (y ≫ ground) (B F s y) h

include he in
/-- Recomputing the canonical contraction after changing the base recovers the
same original pointed family, with uniqueness already forced by the contraction. -/
theorem actualUniversalExpansionComparisonRecomputed_existsUnique :
    ∃! u : Z ≅ pullback (p F) y,
      b ≫ u.hom = C ∧ u.hom ≫ pullback.snd (p F) y = r ∧ t ≫ u.hom = N := by
  let i := actualForgetOnlyMarkGluedBaseChange ground (A F s) h y
  obtain ⟨h₁, h₂, h₃, _⟩ :=
    actualUniversalExpansionComparisonPullback_spec ground F s hs h e he y
  have hf : b ≫ (i ≪≫ E).hom = C := by
    rw [Iso.trans_hom, ← Category.assoc, actualForgetOnlyMarkGluedBaseChange_comparison, h₁]
  refine ⟨i ≪≫ E, ⟨hf, ?_, ?_⟩, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, h₂]
    exact actualForgetOnlyMarkGluedBaseChange_over ground (A F s) h y
  · rw [Iso.trans_hom, ← Category.assoc, actualForgetOnlyMarkGluedBaseChange_section]
    exact h₃
  · intro u hu
    exact Iso.ext (cancelGlued (y ≫ ground) (B F s y) h (hu.1.trans hf.symm))

end WP.AlgebraicGeometry.MarkedCurves
