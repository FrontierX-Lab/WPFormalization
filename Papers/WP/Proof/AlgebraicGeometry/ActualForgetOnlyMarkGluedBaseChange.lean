import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCartesianAffineCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianDescentOnAffinePairs
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedSection

/-! Contraction of a one-pointed family over an arbitrary locally Noetherian test.
The pulled contraction and the new canonical image are compared at the scheme level. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)
    (y : T ⟶ S)

private abbrev B := cartesianStableFamily F y
private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev d := actualForgetOnlyMarkCanonicalAffineGluedComparison (y ≫ s) (B F y) h
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev p := actualForgetOnlyMarkCanonicalAffineGluedProjection (y ≫ s) (B F y) h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h
private abbrev X := actualForgetOnlyMarkCanonicalAffineGlued (y ≫ s) (B F y) h
private abbrev u := pullback.fst F.prestable.projection y
private abbrev r := (B F y).prestable.projection
private abbrev D := actualForgetOnlyMarkCanonicalAffineDiagram s F h

set_option maxRecDepth 5600 in
set_option maxHeartbeats 7200000 in
-- Compare the affine bases and chart projections before applying Cartesian descent.
private theorem descent :
    ∃ t : X s F h y ⟶ Y s F h, IsPullback t (p s F h y) (q s F h) y ∧
      d s F h y ≫ t = u F y ≫ c s F h := by
  apply actualCartesianDescentOnAffinePairs y (r F y) (p s F h y) (q s F h)
    (d s F h y) (u F y ≫ c s F h)
  intro i j w
  obtain ⟨t, ⟨ht, he⟩, _⟩ := actualForgetOnlyMarkCartesianAffineCharts s F h y w
  let H := actualForgetOnlyMarkCanonicalAffineGlued_cartesian (y ≫ s) (B F y) h i
  let L := actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h j
  let e := H.isoPullback
  let a := t ≫ colimit.ι (D s F h) j
  let z := actualForgetOnlyMarkCanonicalAffineComparison (y ≫ s) (B F y) h i
  let v := stableFamilyAffineOpenTotal (B F y) i
  let b := actualForgetOnlyMarkCanonicalAffineProjection (B F y) i
  have ha : IsPullback a b (q s F h) (stableAffineOpenBase i ≫ y) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec y j.property i.property w]
    exact ht.paste_horiz L
  have hz : z ≫ a = v ≫ u F y ≫ c s F h := by
    have hj : actualForgetOnlyMarkCanonicalAffineComparison s F h j ≫ colimit.ι (D s F h) j =
        stableFamilyAffineOpenTotal F j ≫ c s F h :=
      (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h j).symm
    unfold a z
    rw [← Category.assoc, he, Category.assoc, hj, ← Category.assoc, actualStableAffineChange_total,
      Category.assoc]
  let _ : Epi z := actualForgetOnlyMarkCanonicalAffineComparison_epi (y ≫ s) (B F y) h i
  refine ⟨e.inv ≫ a, ?_, z ≫ e.hom, inferInstance, ?_, ?_⟩
  · apply ha.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact (Category.comp_id _).symm
    · exact H.isoPullback_inv_snd.trans (Category.comp_id _).symm
    · simp
    · simp
  · rw [Category.assoc, H.isoPullback_hom_fst]
    exact (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart (y ≫ s) (B F y) h i).symm
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hz

private abbrev A := (descent s F h y).choose
private theorem cart : IsPullback (A s F h y) (p s F h y) (q s F h) y :=
  (descent s F h y).choose_spec.1

/-- Recompute the canonical image after base change or pull it back from the old base. -/
def actualForgetOnlyMarkGluedBaseChange :
    X s F h y ≅ pullback (q s F h) y :=
  (cart s F h y).isoPullback

theorem actualForgetOnlyMarkGluedBaseChange_over :
    (actualForgetOnlyMarkGluedBaseChange s F h y).hom ≫ pullback.snd (q s F h) y =
      p s F h y :=
  (cart s F h y).isoPullback_hom_snd

theorem actualForgetOnlyMarkGluedBaseChange_comparison :
    d s F h y ≫ (actualForgetOnlyMarkGluedBaseChange s F h y).hom =
      actualForgetOnlyMarkPulledComparison s F h y := by
  apply pullback.hom_ext
  · have ha : (actualForgetOnlyMarkGluedBaseChange s F h y).hom ≫ pullback.fst (q s F h) y =
        A s F h y := (cart s F h y).isoPullback_hom_fst
    rw [Category.assoc, ha, actualForgetOnlyMarkPulledComparison, pullback.lift_fst]
    exact (descent s F h y).choose_spec.2
  · rw [Category.assoc, actualForgetOnlyMarkGluedBaseChange_over,
      actualForgetOnlyMarkPulledComparison,
      pullback.lift_snd]
    exact actualForgetOnlyMarkCanonicalAffineGluedComparison_over (y ≫ s) (B F y) h

/-- The same isomorphism preserves the forgotten point, including points on nodes. -/
theorem actualForgetOnlyMarkGluedBaseChange_section :
    actualForgetOnlyMarkContractedSection (y ≫ s) (B F y) h ≫
        (actualForgetOnlyMarkGluedBaseChange s F h y).hom =
      pullback.lift (y ≫ actualForgetOnlyMarkContractedSection s F h) (𝟙 T)
        (by rw [Category.assoc, actualForgetOnlyMarkContractedSection_over, Category.comp_id,
          Category.id_comp]) := by
  change ((B F y).prestable.marks 0 ≫ d s F h y) ≫ _ = _
  rw [Category.assoc, actualForgetOnlyMarkGluedBaseChange_comparison]
  exact actualForgetOnlyMarkContractedSection_pullback s F h y

end WP.AlgebraicGeometry.MarkedCurves
