import Papers.WP.Proof.AlgebraicGeometry.ActualHighPieceSectionProjNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualGeneratedSectionProjComparison

/-! Identify the geometric comparison itself, keeping track of the forgotten point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (K : Type) [Field K] [Algebra R K]

private abbrev q := F.prestable.projection
private abbrev u (i j : Fin m) := (actualOpenFrameTransition O A i j).val
private abbrev unit (i j : Fin m) := (actualOpenFrameTransition O A i j).isUnit
private abbrev B := gradedProjToCoefficients (actualAffineSectionRing_grade (q F) O (u F O A))
private abbrev a := pullback.fst (q F) (Spec.algebraMap R K)
private abbrev r := pullback.snd (q F) (Spec.algebraMap R K)
private abbrev V (i : Fin m) := a F K ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u F O A) (a F K)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F O K) (v F O A K)
private abbrev G := actualZariskiLineSectionRing_grade (V F O K) (v F O A K)
private abbrev p :=
  gradedProjToCoefficients (G F O A K) ≫ Spec.map (affineGroundConstantsTop (r F K))
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F O K) (v F O A K)
  (fun i j => (unit F O A i j).map ((a F K).app (O i ⊓ O j)).hom)

set_option maxRecDepth 6400 in
set_option maxHeartbeats 8400000 in
-- The coefficient ring and the absolute grading yield different presentations of Proj.
/-- The same fibre isomorphism respects the projection and the canonical map on points. -/
theorem actualForgetOnlyMarkCanonicalSectionProj_geometricMap
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (h : 2 < 2 * g) :
    W F O A K = ⊤ ∧
      ∃ E : Proj (G F O A K) ≅ pullback (B F O A) (Spec.algebraMap R K),
        E.hom ≫ pullback.snd (B F O A) (Spec.algebraMap R K) = p F O A K ∧
          c F O A K ≫ E.hom ≫ pullback.fst (B F O A) (Spec.algebraMap R K) =
            (W F O A K).ι ≫ a F K ≫
              actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff h := by
  let W₀ := actualZariskiLineSectionProj_generatedOpen O (u F O A)
  have hW : W₀ = ⊤ := actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff h
  have hX := (actualZariskiLineSectionProj_positiveCover_iff_generatedOpen_eq_top
    O (u F O A)).mpr hW
  have hY := actualZariskiLineSectionProj_hasPositiveCover_pullback O (u F O A) (a F K) hX
  refine ⟨(actualZariskiLineSectionProj_positiveCover_iff_generatedOpen_eq_top _ _).mp hY, ?_⟩
  let H : IsPullback (a F K) (r F K) (q F) (Spec.algebraMap R K) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨d, hd⟩ :=
    actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo F O A h hO hAff
  let E := actualAffineSectionProjIsoOfHighPieceScalarChange (q F) (r F K) (a F K) H O A hO d
    (fun n hn => (hd n hn).2 K _ _ _ H _ (actualZariskiLinePower_pullbackIso O A (a F K) hO n))
  let I := actualAffineSectionRing_groundProjIso (r F K) (V F O K) (v F O A K)
  let J := actualAffineSectionRing_groundProjIso (q F) O (u F O A)
  refine ⟨I.symm ≪≫ E, ?_, ?_⟩
  · have he := actualAffineSectionProjIsoOfHighPieceScalarChange_toBase
      (q F) (r F K) (a F K) H O A hO d
      (fun n hn => (hd n hn).2 K _ _ _ H _ (actualZariskiLinePower_pullbackIso O A (a F K) hO n))
    have hi : I.hom ≫ p F O A K =
        gradedProjToCoefficients (actualAffineSectionRing_grade (r F K) (V F O K) (v F O A K)) :=
      actualAffineSectionRing_groundProjIso_toBase (r F K) (V F O K) (v F O A K)
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he, ← hi, Iso.inv_hom_id_assoc]
  · let _ : IsIso W₀.ι := by rw [hW, ← Scheme.topIso_hom]; infer_instance
    have hJ : actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff h ≫ J.hom =
        actualZariskiLineSectionProj_comparison O (u F O A) (unit F O A) hX := by
      change (inv W₀.ι ≫ actualZariskiLineSectionProj_generatedMap O (u F O A)
        (unit F O A) ≫ J.inv) ≫ J.hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        actualZariskiLineSectionProj_generatedMap_eq_ι_comp_comparison _ _ _ hX,
        IsIso.inv_hom_id_assoc]
    have he := actualAffineSectionProjIsoOfHighPieceScalarChange_natural
      (q F) (r F K) (a F K) H O A hO d
      (fun n hn => (hd n hn).2 K _ _ _ H _ (actualZariskiLinePower_pullbackIso O A (a F K) hO n)) hX
    apply (cancel_mono J.hom).mp
    rw [Iso.trans_hom, Iso.symm_hom, c,
      actualZariskiLineSectionProj_generatedMap_eq_ι_comp_comparison _ _ _ hY]
    simp only [Category.assoc, hJ]
    exact congrArg ((W F O A K).ι ≫ ·) he

end WP.AlgebraicGeometry.MarkedCurves
