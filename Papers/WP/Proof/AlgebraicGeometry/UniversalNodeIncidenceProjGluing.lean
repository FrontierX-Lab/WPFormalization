import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjOverlap
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutCartesian
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Gluing the original affine expansion identifies it with the actual incidence projectivization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance incidenceGluingOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev G := gradedIncidenceGrading u v
private abbrev d (i : Fin 2) := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)
private abbrev left := overlapToNodalChart v false
private abbrev right := overlapToNodalChart u true
private abbrev jL := leftIncidenceProjChartInclusion u v
private abbrev jR := rightIncidenceProjChartInclusion u v

private instance leftEvaluationSpec_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (R := IncidenceProjChartRing u v 0)
      (S := NodeTensor.CoordinateRing B v) (leftIncidenceProjChartEvaluation u v))) := by
  let e := RingEquiv.toCommRingCatIso (R := NodeTensor.CoordinateRing B v)
    (S := IncidenceProjChartRing u v 0) (leftIncidenceProjChartEquiv u v).symm
  let I := Scheme.Spec.mapIso e.op
  change IsIso I.inv
  infer_instance

private instance rightEvaluationSpec_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (R := IncidenceProjChartRing u v 1)
      (S := NodeTensor.CoordinateRing B u) (rightIncidenceProjChartEvaluation u v))) := by
  let e := RingEquiv.toCommRingCatIso (R := NodeTensor.CoordinateRing B u)
    (S := IncidenceProjChartRing u v 1) (rightIncidenceProjChartEquiv u v).symm
  let I := Scheme.Spec.mapIso e.op
  change IsIso I.inv
  infer_instance

private instance : IsOpenImmersion (jL u v) := by
  dsimp only [jL, leftIncidenceProjChartInclusion]
  infer_instance

private instance : IsOpenImmersion (jR u v) := by
  dsimp only [jR, rightIncidenceProjChartInclusion]
  infer_instance

private theorem leftInclusion_range : (jL u v).opensRange = markedNodeIncidenceProj_open u v 0 :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

private theorem rightInclusion_range : (jR u v).opensRange = markedNodeIncidenceProj_open u v 1 :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

private theorem actualOverlap_range (a : B) (b : Bool) :
    (overlapToNodalChart a b).opensRange = PrimeSpectrum.basicOpen (branchCoordinate a b) := by
  let A' := CommRingCat.of (NodeTensor.CoordinateRing B a)
  let c : A' := branchCoordinate a b
  let e := Spec.map (CommRingCat.ofHom (branchLocalizationIso a b).toRingHom)
  let f : Spec (CommRingCat.of (Localization.Away c)) ⟶ Spec A' :=
    Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away c)))
  have : IsIso e := by
    let : IsIso (CommRingCat.ofHom (branchLocalizationIso a b).toRingHom) :=
      (branchLocalizationIso a b).toRingEquiv.toCommRingCatIso.isIso_hom
    dsimp only [e]
    infer_instance
  have h : overlapToNodalChart a b = e ≫ f := by
    rw [overlapToNodalChart, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (branchLocalizationIso_toAlgHom_comp a b).symm)
  have hRange : (overlapToNodalChart a b).opensRange = (e ≫ f).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun k : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec A' => Set.range k) h
  exact hRange.trans ((Scheme.Hom.opensRange_comp_of_isIso e f).trans
    (Scheme.Hom.opensRange_localizationAway (R := A') c))

set_option maxHeartbeats 900000 in
private theorem leftChart_preimage_right :
    jL u v ⁻¹ᵁ (jR u v).opensRange = (left v).opensRange := by
  rw [rightInclusion_range, actualOverlap_range]
  simp only [jL, leftIncidenceProjChartInclusion, markedNodeIncidenceProj_open, Scheme.Hom.comp_preimage]
  rw [
    Proj.awayι_preimage_basicOpen (G u v) (gradedIncidence_variable_degreeOne u v 0) Nat.zero_lt_one
      (gradedIncidence_variable_degreeOne u v 1) Nat.zero_lt_one]
  erw [SpecMap_preimage_basicOpen]
  have h : Away.isLocalizationElem (gradedIncidence_variable_degreeOne u v 0)
      (gradedIncidence_variable_degreeOne u v 1) = incidenceProjChartRatio u v 0 1 := by
    simp only [Away.isLocalizationElem, pow_one, incidenceProjChartRatio]
  rw [h]
  exact congrArg PrimeSpectrum.basicOpen (leftIncidenceProjChart_ratio u v)

set_option maxHeartbeats 900000 in
private theorem rightChart_preimage_left :
    jR u v ⁻¹ᵁ (jL u v).opensRange = (right u).opensRange := by
  rw [leftInclusion_range, actualOverlap_range]
  simp only [jR, rightIncidenceProjChartInclusion, markedNodeIncidenceProj_open, Scheme.Hom.comp_preimage]
  rw [
    Proj.awayι_preimage_basicOpen (G u v) (gradedIncidence_variable_degreeOne u v 1) Nat.zero_lt_one
      (gradedIncidence_variable_degreeOne u v 0) Nat.zero_lt_one]
  erw [SpecMap_preimage_basicOpen]
  have h : Away.isLocalizationElem (gradedIncidence_variable_degreeOne u v 1)
      (gradedIncidence_variable_degreeOne u v 0) = incidenceProjChartRatio u v 1 0 := by
    simp only [Away.isLocalizationElem, pow_one, incidenceProjChartRatio]
  rw [h]
  exact congrArg PrimeSpectrum.basicOpen (rightIncidenceProjChart_ratio u v)

/-- The glued chart comparison from the original expansion to the actual projectivization. -/
def expandedToIncidenceProj : expandedCurve u v ⟶ markedNodeIncidenceProj u v :=
  pushout.desc (jL u v) (jR u v) (incidenceProjChartInclusions_overlap u v)

private theorem chartSquares :
    IsPullback (𝟙 _) (pushout.inl (left v) (right u)) (jL u v) (expandedToIncidenceProj u v) ∧
    IsPullback (𝟙 _) (pushout.inr (left v) (right u)) (jR u v) (expandedToIncidenceProj u v) := by
  apply pushoutCharts_isPullback (left v) (right u)
  · exact (pushout.inl_desc _ _ _).trans (Category.id_comp _).symm
  · exact (pushout.inr_desc _ _ _).trans (Category.id_comp _).symm
  · simpa only [Scheme.Hom.id_preimage] using leftChart_preimage_right u v
  · simpa only [Scheme.Hom.id_preimage] using rightChart_preimage_left u v

private def incidenceCover : (markedNodeIncidenceProj u v).OpenCover :=
  Scheme.Cover.mkOfCovers Bool
    (fun b => Spec (CommRingCat.of (NodeTensor.CoordinateRing B (if b then u else v))))
    (fun b => match b with | false => jL u v | true => jR u v) (by
      intro p
      have hp : p ∈ ⨆ i, markedNodeIncidenceProj_open u v i := by rw [markedNodeIncidenceProj_cover]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      fin_cases i
      · refine ⟨false, ?_⟩
        change p ∈ (jL u v).opensRange
        rw [leftInclusion_range]
        exact hi
      · refine ⟨true, ?_⟩
        change p ∈ (jR u v).opensRange
        rw [rightInclusion_range]
        exact hi) (by
      intro b
      cases b <;> infer_instance)

/-- The actual projectivization of the marked-node incidence algebra is the original glued expansion. -/
def expandedIncidenceProjIso : expandedCurve u v ≅ markedNodeIncidenceProj u v := by
  let f := expandedToIncidenceProj u v
  have : IsIso f := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) (incidenceCover u v)).mpr
    intro b
    change Bool at b
    cases b
    · change IsIso (pullback.snd f (jL u v))
      rw [← (chartSquares u v).1.flip.isoPullback_inv_snd, Category.comp_id]
      infer_instance
    · change IsIso (pullback.snd f (jR u v))
      rw [← (chartSquares u v).2.flip.isoPullback_inv_snd, Category.comp_id]
      infer_instance
  exact asIso f
/-- The actual Laurent overlap occupies precisely the intersection of the
two original incidence basic opens. -/
theorem expandedMarkChart_incidence_opensRange :
    (expandedMarkChart u v ≫ (expandedIncidenceProjIso u v).hom).opensRange =
      markedNodeIncidenceProj_open u v 0 ⊓ markedNodeIncidenceProj_open u v 1 := by
  have h : expandedMarkChart u v ≫ (expandedIncidenceProjIso u v).hom = left v ≫ jL u v := by
    change expandedMarkChart u v ≫ expandedToIncidenceProj u v = _
    rw [expandedMarkChart, Category.assoc, expandedToIncidenceProj, pushout.inl_desc]
    rfl
  calc
    _ = (left v ≫ jL u v).opensRange := by
      ext x
      change x ∈ Set.range (expandedMarkChart u v ≫ (expandedIncidenceProjIso u v).hom) ↔
        x ∈ Set.range (left v ≫ jL u v)
      rw [h]
    _ = _ := by
      rw [Scheme.Hom.opensRange_comp, ← leftChart_preimage_right u v,
        Scheme.Hom.image_preimage_eq_opensRange_inf, leftInclusion_range, rightInclusion_range]


end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
