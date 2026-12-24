import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The original comparison and its closed image are independent of the finite affine frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D E : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev O (i : Fin D.size) : (X F).Opens := (D.opens i).val
private abbrev u (i j : Fin D.size) : Γ(X F, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev unit (i j : Fin D.size) : IsUnit (u F D i j) :=
  (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev W := actualZariskiLineSectionProj_generatedOpen (O F D) (u F D)
private abbrev c := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F) (unit F D)
private abbrev coeff :=
  gradedProjToCoefficients (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev overImage := (c F D).imageι ≫ coeff F D
private abbrev whole (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalComparison F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev onImage (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev groundIso := actualAffineSectionRing_groundProjIso (p F) (O F D) (u F D)

private theorem generated_eq_top (h : 2 < 2 * g) : W F D = ⊤ :=
  actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h

private abbrev PositiveChart :=
  (Σ d : ℕ, {_s : actualZariskiLinePowerSections (O F D) (u F D) d // 0 < d}) × Fin D.size

private abbrev chart (a : PositiveChart F D) :=
  actualZariskiLinePowerSections_chartOpen (O F D) (u F D) a.1.2.val a.2

private theorem positive (h : 2 < 2 * g) :
    actualZariskiLineSectionProj_hasPositiveCover (O F D) (u F D) := by
  intro x
  have hx : x ∈ W F D := by rw [generated_eq_top F D h]; exact Set.mem_univ x
  change x ∈ (⨆ a : PositiveChart F D, chart F D a) at hx
  obtain ⟨⟨⟨d, ⟨s, hd⟩⟩, i⟩, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

private abbrev raw (h : 2 < 2 * g) :=
  actualZariskiLineSectionProj_comparison (O F D) (u F D) (unit F D) (positive F D h)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
-- Both original comparisons restrict to the same evaluation on each positive chart.
private theorem whole_comp_groundIso (h : 2 < 2 * g) :
    whole F D h ≫ (groundIso F D).hom = raw F D h := by
  have hW := generated_eq_top F D h
  let : IsIso (W F D).ι := by rw [hW, ← Scheme.topIso_hom]; infer_instance
  let Q := (X F).openCoverOfIsOpenCover (chart F D) hW
  apply Q.hom_ext
  intro a
  let leW : chart F D a ≤ W F D := le_iSup (chart F D) a
  have he : (chart F D a).ι ≫ inv (W F D).ι = (X F).homOfLE leW := by
    apply (cancel_mono (W F D).ι).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.homOfLE_ι]
  change (chart F D a).ι ≫ ((inv (W F D).ι ≫
    actualZariskiLineSectionProj_generatedMap (O F D) (u F D) (unit F D) ≫
      (groundIso F D).inv) ≫ (groundIso F D).hom) = (chart F D a).ι ≫ raw F D h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, he]
  exact (actualZariskiLineSectionProj_generatedMap_chart (O F D) (u F D)
    a.1.2.val a.2 a.1.2.property (unit F D)).trans
    (actualZariskiLineSectionProj_comparison_chart (O F D) (u F D) (unit F D)
      (positive F D h) a.1.2.val a.2 a.1.2.property).symm

private abbrev ringChange := actualRankOneSectionRing_isoOfSheafIso (O F D) D.frame
  (O F E) E.frame (Iso.refl (actualStableCanonicalModuleLine_arbitraryBase F)) D.covers E.covers

private abbrev rawChange := projectiveIsoOfDegreeAgreement (ringChange F D E).toRingEquiv
  (actualRankOneSectionRing_isoOfSheafIso_mem_grade (O F D) D.frame (O F E) E.frame
    (Iso.refl (actualStableCanonicalModuleLine_arbitraryBase F)) D.covers E.covers)

private abbrev reframe := groundIso F D ≪≫ rawChange F D E ≪≫ (groundIso F E).symm

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem rawChange_over :
    (rawChange F D E).hom ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F E) (u F E)) =
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F D) (u F D)) :=
  gradedProjAlgebraEquiv_over (ringChange F D E)
    (actualRankOneSectionRing_isoOfSheafIso_mem_grade (O F D) D.frame (O F E) E.frame
      (Iso.refl (actualStableCanonicalModuleLine_arbitraryBase F)) D.covers E.covers)

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem reframe_over : (reframe F D E).hom ≫ coeff F E = coeff F D := by
  let s := Spec.map (affineGroundConstantsTop (p F))
  let f := gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F E) (u F E))
  have hE : (groundIso F E).inv ≫ coeff F E = f ≫ s := by
    have hb : (groundIso F E).hom ≫ (f ≫ s) = coeff F E :=
      actualAffineSectionRing_groundProjIso_toBase (p F) (O F E) (u F E)
    calc
      _ = (groundIso F E).inv ≫ (groundIso F E).hom ≫ (f ≫ s) :=
        congrArg ((groundIso F E).inv ≫ ·) hb.symm
      _ = _ := (groundIso F E).inv_hom_id_assoc _
  change ((groundIso F D).hom ≫ (rawChange F D E).hom ≫ (groundIso F E).inv) ≫
    coeff F E = _
  simp only [Category.assoc, hE]
  change (groundIso F D).hom ≫ (rawChange F D E).hom ≫
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F E) (u F E)) ≫ s = _
  rw [← Category.assoc (rawChange F D E).hom, rawChange_over]
  exact actualAffineSectionRing_groundProjIso_toBase (p F) (O F D) (u F D)

private theorem whole_reframe (h : 2 < 2 * g) :
    whole F D h ≫ (reframe F D E).hom = whole F E h := by
  have hRaw : raw F D h ≫ (rawChange F D E).hom = raw F E h := by
    apply (cancel_mono (rawChange F D E).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (actualRankOneSectionProj_comparison_isoOfSheafIso (O F D) D.frame (O F E) E.frame
      (Iso.refl (actualStableCanonicalModuleLine_arbitraryBase F)) D.covers E.covers
      (positive F D h) (positive F E h)).symm
  change whole F D h ≫ ((groundIso F D).hom ≫ (rawChange F D E).hom ≫
    (groundIso F E).inv) = whole F E h
  rw [← Category.assoc, ← Category.assoc, whole_comp_groundIso, hRaw,
    ← whole_comp_groundIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem whole_ker (h : 2 < 2 * g) : (whole F D h).ker = (c F D).ker := by
  let : IsIso (W F D).ι := by rw [generated_eq_top F D h, ← Scheme.topIso_hom]; infer_instance
  change (inv (W F D).ι ≫ c F D).ker = _
  exact Scheme.Hom.ker_comp_of_isIso _ _

private theorem onImage_comp (h : 2 < 2 * g) :
    onImage F D h ≫ (c F D).imageι = whole F D h :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame
    D.covers (fun i => (D.opens i).property) h).2.2.1

set_option maxRecDepth 4500 in
set_option maxHeartbeats 6700000 in
-- Transfer the defining ideal sheaf along the actual graded frame comparison.
/-- The true scheme images of two choices of finite affine canonical frames are
isomorphic over the original base, compatibly with the original contraction maps. -/
theorem actualForgetOnlyMarkCanonicalImageOfFrames_iso (h : 2 < 2 * g) :
    ∃ i : (c F D).image ≅ (c F E).image,
      onImage F D h ≫ i.hom = onImage F E h ∧ i.hom ≫ overImage F E = overImage F D := by
  let v := (c F D).imageι ≫ (reframe F D E).hom
  have hKer : v.ker = (c F E).imageι.ker := by
    change ((c F D).ker.subschemeι ≫ (reframe F D E).hom).ker =
      (c F E).ker.subschemeι.ker
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι, ← whole_ker F D h,
      ← Scheme.Hom.ker_comp, whole_reframe, whole_ker]
  let i := IsClosedImmersion.lift (c F E).imageι v hKer.ge
  have hi : i ≫ (c F E).imageι = v := IsClosedImmersion.lift_fac _ _ _
  let : IsClosedImmersion v := inferInstanceAs
    (IsClosedImmersion ((c F D).imageι ≫ (reframe F D E).hom))
  let : IsIso i := IsClosedImmersion.isIso_of_ker_eq _ _ _ hi hKer
  refine ⟨asIso i, ?_, ?_⟩
  · change onImage F D h ≫ i = onImage F E h
    apply (cancel_mono (c F E).imageι).mp
    rw [Category.assoc, hi]
    change onImage F D h ≫ ((c F D).imageι ≫ (reframe F D E).hom) = _
    rw [← Category.assoc, onImage_comp, whole_reframe, onImage_comp]
  · change i ≫ ((c F E).imageι ≫ coeff F E) = _
    rw [← Category.assoc, hi]
    change ((c F D).imageι ≫ (reframe F D E).hom) ≫ coeff F E = _
    rw [Category.assoc, reframe_over]

end WP.AlgebraicGeometry.MarkedCurves
