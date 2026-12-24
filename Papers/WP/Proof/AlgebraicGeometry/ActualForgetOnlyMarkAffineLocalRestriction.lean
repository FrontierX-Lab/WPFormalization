import Papers.WP.Proof.AlgebraicGeometry.ActualHighPieceSectionProjNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualGeneratedSectionProjComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatIntoFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase

/-! The canonical image over a local base is Cartesian under arbitrary affine Noetherian
changes of coefficients. The chosen target frames need not be pulled frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Affine

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
  (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin D.size) : (X F).Opens := (D.opens i).val
private abbrev u (i j : Fin D.size) : Γ(X F, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev hU (i j : Fin D.size) : IsUnit (u F D i j) :=
  (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev W := actualZariskiLineSectionProj_generatedOpen (O F D) (u F D)
private abbrev G := actualAffineSectionRing_grade (q F) (O F D) (u F D)
private abbrev b := gradedProjToCoefficients (G F D)
private abbrev I := actualAffineSectionRing_groundProjIso (q F) (O F D) (u F D)
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F) (hU F D)
private abbrev imageBase := (a F D).imageι ≫ b F D
private abbrev whole (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalComparison F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev onImage (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

private theorem w_top (h : 2 < 2 * g) : W F D = ⊤ :=
  actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h

private theorem positive (h : 2 < 2 * g) :
    actualZariskiLineSectionProj_hasPositiveCover (O F D) (u F D) :=
  (actualZariskiLineSectionProj_positiveCover_iff_generatedOpen_eq_top (O F D) (u F D)).mpr
    (w_top F D h)

private abbrev raw (h : 2 < 2 * g) :=
  actualZariskiLineSectionProj_comparison (O F D) (u F D) (hU F D) (positive F D h)

private theorem whole_eq_raw (h : 2 < 2 * g) : whole F D h ≫ (I F D).hom = raw F D h := by
  let _ : IsIso (W F D).ι := by rw [w_top F D h, ← Scheme.topIso_hom]; infer_instance
  change (inv (W F D).ι ≫ actualZariskiLineSectionProj_generatedMap
    (O F D) (u F D) (hU F D) ≫ (I F D).inv) ≫ (I F D).hom = raw F D h
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    actualZariskiLineSectionProj_generatedMap_eq_ι_comp_comparison (O F D) (u F D) (hU F D)
      (positive F D h), IsIso.inv_hom_id_assoc]

private theorem image_comp (h : 2 < 2 * g) : onImage F D h ≫ (a F D).imageι = whole F D h :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h).2.2.1

private theorem imageι_iso (h : 2 < 2 * g) : IsIso (a F D).imageι := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  have hAff (i : Fin D.size) : IsAffineOpen (O F D i) := (D.opens i).property
  have hTop (i : Fin D.size) : IsAffineOpen (⊤ ⊓ O F D i) := by
    rw [top_inf_eq]
    exact hAff i
  have hOverlap (i j : Fin D.size) : IsAffineOpen (⊤ ⊓ (O F D i ⊓ O F D j)) := by
    simpa only [top_inf_eq] using (D.opens i).property.inf (D.opens j).property
  let _ : IsProper (a F D) := (actualAffineSectionProj_generatedMap_proper_surjective
    (O F D) (u F D) hTop hOverlap (hU F D) (q F) (w_top F D h)).1
  let r := actualZariskiLineSectionProj_generatedMap (O F D) (u F D) (hU F D)
  have hr : r = a F D ≫ (I F D).hom := by
    change r = (r ≫ (I F D).inv) ≫ (I F D).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let _ : QuasiCompact r := hr.symm ▸ (inferInstance : QuasiCompact (a F D ≫ (I F D).hom))
  exact actualAffineSectionProj_generatedImage_isIso (O F D) (u F D) (hU F D) hTop hOverlap (q F)

end Affine

section Change

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra ℂ R] [IsNoetherianRing K] [Algebra ℂ K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev y := Spec.algebraMap R K
variable (B : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1)
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase B)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9500000 in
-- Identify the literal images with Proj, and use the comparison in high degrees.
private theorem arbitraryBaseChange_of_line (v : X B ⟶ X F)
    (H : IsPullback v (q B) (q F) (y (R := R) (K := K)))
    (e : (Scheme.Modules.pullback v).obj (actualStableCanonicalModuleLine_arbitraryBase F) ≅
      actualStableCanonicalModuleLine_arbitraryBase B) (h : 2 < 2 * g) :
    ∃ c : (a B D').image ⟶ (a F D).image,
      IsPullback c (imageBase B D') (imageBase F D) (y (R := R) (K := K)) ∧
        onImage B D' h ≫ c = v ≫ onImage F D h := by
  let _ : IsProper (q F) := F.prestable.proper
  let f := y (R := R) (K := K)
  let U := fun i => v ⁻¹ᵁ O F D i
  let w := actualZariskiGluedLine_restrictTransition (O F D) (u F D) v
  let I₀ := actualAffineSectionRing_groundProjIso (q B) U w
  obtain ⟨n, hn⟩ := actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo
    F (O F D) D.frame h D.covers (fun i => (D.opens i).property)
  let P := actualAffineSectionProjIsoOfHighPieceScalarChange (q F) (q B) v H (O F D) D.frame
    D.covers n (fun d hd => (hn d hd).2 K (X B) v (q B) H _
      (actualZariskiLinePower_pullbackIso (O F D) D.frame v D.covers d))
  have hP := actualAffineSectionProjIsoOfHighPieceScalarChange_toBase (q F) (q B) v H
    (O F D) D.frame D.covers n (fun d hd => (hn d hd).2 K (X B) v (q B) H _
      (actualZariskiLinePower_pullbackIso (O F D) D.frame v D.covers d))
  have hNatural := actualAffineSectionProjIsoOfHighPieceScalarChange_natural (q F) (q B) v H
    (O F D) D.frame D.covers n (fun d hd => (hn d hd).2 K (X B) v (q B) H _
      (actualZariskiLinePower_pullbackIso (O F D) D.frame v D.covers d)) (positive F D h)
  let t := actualRankOneSectionRing_groundReframePullback (O F D) D.frame
    (O B D') D'.frame (q B) v e D.covers D'.covers
  let ht := actualRankOneSectionRing_groundReframePullback_mem_grade (O F D) D.frame
    (O B D') D'.frame (q B) v e D.covers D'.covers
  let Q := projectiveIsoOfDegreeAgreement t.toRingEquiv ht
  let L := Q.symm ≪≫ P
  have hL₂ : L.hom ≫ pullback.snd (b F D) f = b B D' := by
    change (Q.inv ≫ P.hom) ≫ pullback.snd (b F D) f = _
    rw [Category.assoc, hP]
    have hQ : Q.hom ≫ b B D' =
        gradedProjToCoefficients (actualAffineSectionRing_grade (q B) U w) :=
      gradedProjAlgebraEquiv_over t ht
    rw [← hQ, Iso.inv_hom_id_assoc]
  let eR := actualRankOneSectionRing_reframePullback (O F D) D.frame (O B D') D'.frame v e
    D.covers D'.covers
  let hR := actualRankOneSectionRing_reframePullback_mem_grade (O F D) D.frame (O B D') D'.frame v e
    D.covers D'.covers
  let J := projectiveIsoOfDegreeAgreement eR hR
  have hJ : Q ≪≫ I B D' = I₀ ≪≫ J := by
    unfold Q I I₀ J actualAffineSectionRing_groundProjIso
    rw [← projectiveIsoOfDegreeAgreement_trans, ← projectiveIsoOfDegreeAgreement_trans]
    congr 1
  let hU₀ :=
    actualZariskiLineSectionProj_hasPositiveCover_pullback (O F D) (u F D) v (positive F D h)
  have hRef := actualRankOneSectionProj_comparison_reframePullback (O F D) D.frame
    (O B D') D'.frame v e D.covers D'.covers hU₀ (positive B D' h)
  have hWhole : whole B D' h ≫ L.hom ≫ pullback.fst (b F D) f = v ≫ whole F D h := by
    apply (cancel_mono (I F D).hom).mp
    have hB : whole B D' h = raw B D' h ≫ (I B D').inv := by
      rw [← whole_eq_raw B D' h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hF := whole_eq_raw F D h
    rw [Category.assoc v, hF, hB]
    have hJ' : (I B D').inv ≫ Q.inv = J.inv ≫ I₀.inv := congrArg Iso.inv hJ
    simp only [L, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc (I B D').inv Q.inv, hJ', Category.assoc,
      ← Category.assoc _ J.inv, hRef]
    exact hNatural
  let _ := imageι_iso F D h
  let _ := imageι_iso B D' h
  let L' := asIso (a B D').imageι ≪≫ L
  let c := L'.hom ≫ pullback.fst (b F D) f ≫ inv (a F D).imageι
  have hc : c ≫ (a F D).imageι = L'.hom ≫ pullback.fst (b F D) f := by
    simp only [c, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨c, ?_, ?_⟩
  · apply (IsPullback.of_hasPullback (b F D) f).of_iso' L' (asIso (a F D).imageι)
      (Iso.refl _) (Iso.refl _)
    · exact hc.symm
    · change ((a B D').imageι ≫ L.hom) ≫ pullback.snd (b F D) f =
        ((a B D').imageι ≫ b B D') ≫ 𝟙 _
      rw [Category.assoc, hL₂, Category.comp_id]
    · simp only [imageBase, Iso.refl_hom, Category.comp_id, asIso_hom]
    · exact Category.comp_id f
  · apply (cancel_mono (a F D).imageι).mp
    rw [Category.assoc, hc, Category.assoc, image_comp F D h]
    change onImage B D' h ≫ ((a B D').imageι ≫ L.hom) ≫ pullback.fst (b F D) f = _
    rw [Category.assoc (a B D').imageι, ← Category.assoc (onImage B D' h) (a B D').imageι,
      image_comp B D' h]
    exact hWhole

/-- The restriction from a local base accepts any frames on the new family. -/
theorem actualForgetOnlyMarkCanonicalImage_localBaseChange
    (D'₂ : ActualStableCanonicalFiniteFramesArbitraryBase
      (cartesianStableFamily F (y (R := R) (K := K)))) (h : 2 < 2 * g) :
    let f := y (R := R) (K := K)
    let J := cartesianStableFamily F f
    ∃ c : (a J D'₂).image ⟶ (a F D).image,
      IsPullback c (imageBase J D'₂) (imageBase F D) f ∧
        onImage J D'₂ h ≫ c = pullback.fst (q F) f ≫ onImage F D h := by
  dsimp only
  exact arbitraryBaseChange_of_line F D _ D'₂ _ (IsPullback.of_hasPullback (q F) y)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y) h

/-- The canonical contraction over a local ring commutes with affine base change after the
original marked identification of its source family. -/
theorem actualForgetOnlyMarkCanonicalImage_localBaseChangeOfMarkedIso
    (m : MarkedFamilyIso B.prestable.projection
      (cartesianStableFamily F (y (R := R) (K := K))).prestable.projection
      B.prestable.marks (cartesianStableFamily F (y (R := R) (K := K))).prestable.marks)
    (h : 2 < 2 * g) :
    ∃ c : (a B D').image ⟶ (a F D).image,
      IsPullback c (imageBase B D') (imageBase F D) (y (R := R) (K := K)) ∧
        onImage B D' h ≫ c =
          (m.iso.hom ≫ pullback.fst (q F) (y (R := R) (K := K))) ≫ onImage F D h := by
  let f := y (R := R) (K := K)
  let J := cartesianStableFamily F f
  let x := pullback.fst (q F) f
  let v := m.iso.hom ≫ x
  have hm : m.iso.hom ≫ pullback.snd (q F) f = q B := m.hom_over
  let H : IsPullback v (q B) (q F) f :=
    (IsPullback.of_hasPullback (q F) f).of_iso' m.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [v, x]) (hm.trans (Category.comp_id _).symm) (by simp) (by simp)
  let e : (Scheme.Modules.pullback v).obj (actualStableCanonicalModuleLine_arbitraryBase F) ≅
      actualStableCanonicalModuleLine_arbitraryBase B :=
    (Scheme.Modules.pullbackComp m.iso.hom x).symm.app
      (actualStableCanonicalModuleLine_arbitraryBase F) ≪≫
      (Scheme.Modules.pullback m.iso.hom).mapIso
        (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F f) ≪≫
      actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := J) (H := B) m
  exact arbitraryBaseChange_of_line F D B D' v H e h

end Change

end WP.AlgebraicGeometry.MarkedCurves
