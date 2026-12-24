import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalModelFromFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionProjEventuallyFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalProjGeometricallyReduced

/-! The original family supplies a flat canonical contraction image with geometrically
reduced fibres, without requiring a frame choice or flatness from the caller. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev D := actualStableCanonicalFiniteFrames_arbitraryBase F
private abbrev O (i : Fin (D F).size) : (X F).Opens := ((D F).opens i).val
private abbrev A := (D F).frame
private abbrev u (i j : Fin (D F).size) : Γ(X F, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (A F) i j
private abbrev hu (i j : Fin (D F).size) : IsUnit (u F i j) :=
  (actualOpenFrameTransition (O F) (A F) i j).isUnit
private abbrev a := actualAffineSectionProj_generatedMap (O F) (u F) (q F) (hu F)
private abbrev b := gradedProjToCoefficients (actualAffineSectionRing_grade (q F) (O F) (u F))

set_option maxRecDepth 4700 in
set_option maxHeartbeats 7300000 in
-- Transport reducedness through the pullback of the actual schematic image immersion.
/-- The same actual canonical image already used for the original contraction is flat
over its original Noetherian local base and has geometrically reduced fibres. -/
theorem actualForgetOnlyMarkCanonicalLocalProjection_flatReduced (hRange : 2 < 2 * g) :
    Flat (actualForgetOnlyMarkCanonicalLocalProjection F) ∧
      GeometricallyReduced (actualForgetOnlyMarkCanonicalLocalProjection F) := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  have hO : iSup (O F) = ⊤ := (D F).covers
  have hAff (i : Fin (D F).size) : IsAffineOpen (O F i) := ((D F).opens i).property
  have hTop (i : Fin (D F).size) : IsAffineOpen (⊤ ⊓ O F i) := by
    simpa only [top_inf_eq] using hAff i
  have hOverlap (i j : Fin (D F).size) : IsAffineOpen (⊤ ⊓ (O F i ⊓ O F j)) := by
    simpa only [top_inf_eq] using (hAff i).inf (hAff j)
  have hCover := actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F) (A F) hO hAff hRange
  obtain ⟨n, hn⟩ := actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo
    F (O F) (A F) hRange hO hAff
  have hFlat (d : ℕ) (hd : n ≤ d) :
      Module.Flat R (actualAffinePowerSections (q F) (O F) (u F) d) :=
    (hn d hd).1
  have hReduced : GeometricallyReduced (b F) :=
    actualForgetOnlyMarkCanonicalSectionProj_geometricallyReduced F (O F) (A F) hRange hO hAff
  change Flat ((a F).imageι ≫ b F) ∧ GeometricallyReduced ((a F).imageι ≫ b F)
  refine ⟨actualAffineSectionProj_generatedImage_flat_of_eventuallyFlat (q F) (O F) (u F)
    (hu F) hTop hOverlap hCover n hFlat, ?_⟩
  let f := actualZariskiLineSectionProj_generatedMap (O F) (u F) (hu F)
  let e := actualAffineSectionRing_groundProjIso (q F) (O F) (u F)
  let _ : IsProper (a F) := (actualAffineSectionProj_generatedMap_proper_surjective (O F) (u F)
    hTop hOverlap (hu F) (q F) hCover).1
  have hF : f = a F ≫ e.hom := by
    change f = (f ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let _ : QuasiCompact f := hF.symm ▸ (inferInstance : QuasiCompact (a F ≫ e.hom))
  let _ : IsIso (a F).imageι :=
    actualAffineSectionProj_generatedImage_isIso (O F) (u F) (hu F) hTop hOverlap (q F)
  let _ : GeometricallyReduced (b F) := hReduced
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  let _ : IsReduced (pullback (b F) y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback (b F) y)
  let j := pullback.snd (a F).imageι (pullback.fst (b F) y)
  let E := pullbackRightPullbackFstIso (b F) y (a F).imageι
  exact isReduced_of_isOpenImmersion (E.inv ≫ j)

/-- The original local curve maps properly and surjectively to its flat canonical contraction.
Its geometrically reduced fibres are connected and have dimension at most one. -/
theorem actualForgetOnlyMarkCanonicalLocalModelWithFlatReduced (hRange : 2 < 2 * g) :
    let c := actualForgetOnlyMarkCanonicalLocalMap F hRange
    let p := actualForgetOnlyMarkCanonicalLocalProjection F
    IsProper c ∧ Surjective c ∧ c ≫ p = F.prestable.projection ∧ IsProper p ∧
      Flat p ∧ GeometricallyReduced p ∧ GeometricallyConnected p ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
        topologicalKrullDim ↥(pullback p y) ≤ 1 := by
  obtain ⟨hProper, hSurj, hOver, hProperBase, hConnected, hDim⟩ :=
    actualForgetOnlyMarkCanonicalLocalModelFromFamily F hRange
  obtain ⟨hFlat, hReduced⟩ := actualForgetOnlyMarkCanonicalLocalProjection_flatReduced F hRange
  exact ⟨hProper, hSurj, hOver, hProperBase, hFlat, hReduced, hConnected, hDim⟩

end WP.AlgebraicGeometry.MarkedCurves
