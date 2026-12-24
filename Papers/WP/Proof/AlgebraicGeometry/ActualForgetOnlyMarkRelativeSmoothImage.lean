import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricComparisonMap
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricSmoothImage

/-! Test the original marked point on the relative section Proj over a local ring. -/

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


private abbrev noneAt : Fin 0 → (Spec (CommRingCat.of K) ⟶ pullback (q F) (Spec.algebraMap R K)) :=
  Fin.elim0

set_option maxRecDepth 6600 in
set_option maxHeartbeats 9500000 in
-- The mark is lifted through the generated open and then compared on both projections.
/-- A smooth marked image in the actual fibre of the relative Proj forces finiteness
of the automorphisms of the original curve after the section is forgotten. -/
theorem actualForgetOnlyMarkCanonicalSectionProj_finite_of_smoothMarkedImage
    [IsAlgClosed K] [CharZero K] (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (h : 2 < 2 * g) [LocallyOfFiniteType (B F O A)]
    (hs : ∀ w : Spec (CommRingCat.of K) ⟶ pullback (B F O A) (Spec.algebraMap R K),
      w ≫ pullback.fst (B F O A) (Spec.algebraMap R K) =
        Spec.algebraMap R K ≫ F.prestable.marks 0 ≫
          actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff h →
      w ≫ pullback.snd (B F O A) (Spec.algebraMap R K) = 𝟙 _ →
      SmoothAt (pullback.snd (B F O A) (Spec.algebraMap R K)) (w (IsLocalRing.closedPoint K))) :
    Finite (MarkedFamilyIso (r F K) (r F K) (noneAt F K) (noneAt F K)) := by
  let y := Spec.algebraMap R K
  let X := pullback (q F) y
  let hred : IsReduced X := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let hnoeth : AlgebraicGeometry.IsNoetherian X :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let hproper : IsProper (r F K) := (F.prestable.geometricFibres K y).proper
  obtain ⟨_, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  have hm : W F O A K = ⊤ ∧
      ∃ E : Proj (G F O A K) ≅ pullback (B F O A) y,
        E.hom ≫ pullback.snd (B F O A) y = p F O A K ∧
          c F O A K ≫ E.hom ≫ pullback.fst (B F O A) y =
            (W F O A K).ι ≫ a F K ≫
              actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff h :=
    actualForgetOnlyMarkCanonicalSectionProj_geometricMap F O A K hO hAff h
  obtain ⟨hW, E, he, hc⟩ := hm
  let _ : IsIso (W F O A K).ι := by rw [hW, ← Scheme.topIso_hom]; infer_instance
  let hft : LocallyOfFiniteType (p F O A K) := by rw [← he]; infer_instance
  let t : Spec (CommRingCat.of K) ⟶ X := (cartesianStableFamily F y).prestable.marks 0
  let z := t ≫ inv (W F O A K).ι
  have hz : z ≫ (W F O A K).ι = t := by
    unfold z
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let w := z ≫ c F O A K ≫ E.hom
  have h₁ : w ≫ pullback.fst (B F O A) y = y ≫ F.prestable.marks 0 ≫
      actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff h := by
    have ht : t ≫ a F K = y ≫ F.prestable.marks 0 :=
      cartesianMarks_fst (q F) y F.prestable.marks F.prestable.section_eq 0
    change (z ≫ c F O A K ≫ E.hom) ≫ pullback.fst (B F O A) y = _
    rw [Category.assoc z, Category.assoc (c F O A K), hc, ← Category.assoc z, hz,
      ← Category.assoc t, ht, Category.assoc]
  have hp : c F O A K ≫ p F O A K = (W F O A K).ι ≫ r F K := by
    let I := actualAffineSectionRing_groundProjIso (r F K) (V F O K) (v F O A K)
    have hi : I.hom ≫ p F O A K =
        gradedProjToCoefficients (actualAffineSectionRing_grade (r F K) (V F O K) (v F O A K)) :=
      actualAffineSectionRing_groundProjIso_toBase (r F K) (V F O K) (v F O A K)
    rw [← I.inv_hom_id_assoc (p F O A K), hi, ← Category.assoc]
    exact actualAffineSectionProj_generatedMap_over (V F O K) (v F O A K) (r F K)
      (fun i j => (unit F O A i j).map ((a F K).app (O i ⊓ O j)).hom)
  have h₂ : w ≫ pullback.snd (B F O A) y = 𝟙 _ := by
    change (z ≫ c F O A K ≫ E.hom) ≫ pullback.snd (B F O A) y = _
    rw [Category.assoc z, Category.assoc (c F O A K), he, hp, ← Category.assoc z, hz]
    exact (cartesianStableFamily F y).prestable.section_eq 0
  let k := IsLocalRing.closedPoint K
  have hk : (z k).val = t k := congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f k) hz
  have hh : SmoothAt (p F O A K) (c F O A K (z k)) := by
    rw [← he]
    exact actualSmoothAt_etaleLift (pullback.snd (B F O A) y) E.hom (hs w h₁ h₂)
  exact @actualForgetOnlyMarkGeometricCanonical_finite_of_smoothImage
    R K _ _ _ _ g F y m _ O A hred hnoeth hproper e hO hAff h hft (z k) hk hh

end WP.AlgebraicGeometry.MarkedCurves
