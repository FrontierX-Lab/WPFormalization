import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGeneratedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreGeneratedImage
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalFiniteFramesArbitraryBase

/-! The original canonical comparison is defined on the whole original
curve, and its bad component maps to one actual point of its kernel image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g m : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev hunit (i j : Fin m) : IsUnit (u F O A i j) :=
  (actualOpenFrameTransition O A i j).isUnit
private abbrev W := actualZariskiLineSectionProj_generatedOpen O (u F O A)
private abbrev G := actualAffineSectionRing_grade (p F) O (u F O A)
private abbrev b := gradedProjToCoefficients (G F O A)
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F) (hunit F O A)

private theorem generatedOpenι_isIso
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    IsIso (W F O A).ι := by
  have hW : W F O A = ⊤ :=
    actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  rw [hW, ← Scheme.topIso_hom]
  infer_instance

/-- The original curve maps to its actual affine-ground canonical
section Proj by the original generated comparison on the full open. -/
def actualForgetOnlyMarkCanonical_globalComparison
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    X F ⟶ Proj (G F O A) := by
  letI := generatedOpenι_isIso F O A hO hAff hRange
  exact inv (W F O A).ι ≫ a F O A

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4200000 in
-- Transport the homogeneous basic open through the original Proj equivalence.
/-- An original homogeneous section gives exactly its actual nonvanishing
open under the whole original canonical comparison. -/
theorem actualForgetOnlyMarkCanonical_globalComparison_preimage_positive
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) {d : ℕ}
    (s : actualZariskiLinePowerSections O (u F O A) d) (hd : 0 < d) :
    actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange ⁻¹ᵁ
      Proj.basicOpen (G F O A) (actualAffineSectionRing_gradeInclusion (p F) O (u F O A) d s) =
        actualZariskiLinePowerSections_nonvanishing O (u F O A) s := by
  let _ := generatedOpenι_isIso F O A hO hAff hRange
  let E := actualAffineSectionRing_groundProjIso (p F) O (u F O A)
  let t := actualAffineSectionRing_gradeInclusion (p F) O (u F O A) d s
  have hChart : E.inv ⁻¹ᵁ Proj.basicOpen (G F O A) t =
      Proj.basicOpen (actualZariskiLineSectionRing_grade O (u F O A))
        (actualZariskiLineSectionRing_gradeInclusion O (u F O A) d s) := by
    unfold E actualAffineSectionRing_groundProjIso projectiveIsoOfDegreeAgreement
    rw [Proj.map_preimage_basicOpen]
    rfl
  change (inv (W F O A).ι ≫
    (actualZariskiLineSectionProj_generatedMap O (u F O A) (hunit F O A) ≫ E.inv)) ⁻¹ᵁ
      Proj.basicOpen (G F O A) t = _
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hChart,
    actualZariskiLineSectionProj_generatedMap_preimage O (u F O A) s hd,
    ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

set_option maxRecDepth 4100 in
set_option maxHeartbeats 3900000 in
-- Compare the original full-open map with the existing relative Proj structure map.
/-- The full original canonical comparison is proper and surjective,
and its composition with the original coefficient projection is the
original structure morphism. -/
theorem actualForgetOnlyMarkCanonical_globalComparison_properSurjective
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    let f := actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange
    IsProper f ∧ Surjective f ∧ f ≫ b F O A = p F := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  let _ := generatedOpenι_isIso F O A hO hAff hRange
  have hW := actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  have hTop (i : Fin m) : IsAffineOpen (⊤ ⊓ O i) := by simpa only [top_inf_eq] using hAff i
  have hOverlap (i j : Fin m) : IsAffineOpen (⊤ ⊓ (O i ⊓ O j)) := by
    let _ : IsSeparated (terminal.from (X F)) := by
      rw [← terminal.comp_from (p F)]
      infer_instance
    let _ : IsClosedImmersion (pullback.diagonal (terminal.from (X F))) := inferInstance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (X F))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (X F) hDiagonal _ _ (hAff i) (hAff j)
  obtain ⟨hProper, hSurj, _⟩ :=
    actualAffineSectionProj_generatedMap_proper_surjective O (u F O A)
      hTop hOverlap (hunit F O A) (p F) hW
  let _ : IsProper (a F O A) := hProper
  let _ : Surjective (a F O A) := hSurj
  change IsProper (inv (W F O A).ι ≫ a F O A) ∧ Surjective (inv (W F O A).ι ≫ a F O A) ∧ _
  refine ⟨inferInstance, inferInstance, ?_⟩
  change (inv (W F O A).ι ≫ a F O A) ≫ b F O A = _
  rw [Category.assoc, show a F O A ≫ b F O A = (W F O A).ι ≫ p F from
    actualAffineSectionProj_generatedMap_over O (u F O A) (p F) (hunit F O A),
    IsIso.inv_hom_id_assoc]

/-- The actual morphism from the original curve to the kernel subscheme
of its original canonical comparison. -/
def actualForgetOnlyMarkCanonical_globalImageMap
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    X F ⟶ (a F O A).image := by
  letI := generatedOpenι_isIso F O A hO hAff hRange
  exact inv (W F O A).ι ≫ (a F O A).toImage

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4200000 in
-- Use properness of the original generated comparison to reach its kernel image.
/-- The original curve maps properly and surjectively onto its actual
kernel image, whose original structure map is universally closed. -/
theorem actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    let f := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
    IsProper f ∧ Surjective f ∧
      f ≫ (a F O A).imageι =
        actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange ∧
      f ≫ (a F O A).imageι ≫ b F O A = p F ∧
      UniversallyClosed ((a F O A).imageι ≫ b F O A) := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ := generatedOpenι_isIso F O A hO hAff hRange
  let f := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
  let h := actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange
  have hW := actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  obtain ⟨hProper, hSurj⟩ := actualAffineSectionProj_generatedImage_properSurjective
    (p F) O (u F O A) (hunit F O A) hW
  let _ : IsProper (a F O A).toImage := hProper
  let _ : Surjective (a F O A).toImage := hSurj
  let _ : IsProper f := inferInstanceAs (IsProper (inv (W F O A).ι ≫ (a F O A).toImage))
  let _ : Surjective f := inferInstanceAs (Surjective (inv (W F O A).ι ≫ (a F O A).toImage))
  have hf : f ≫ (a F O A).imageι = h := by
    change (inv (W F O A).ι ≫ (a F O A).toImage) ≫ (a F O A).imageι =
      inv (W F O A).ι ≫ a F O A
    simp only [Category.assoc, Scheme.Hom.toImage_imageι]
  have hb : f ≫ (a F O A).imageι ≫ b F O A = p F := by
    rw [← Category.assoc, hf]
    exact (actualForgetOnlyMarkCanonical_globalComparison_properSurjective F O A hO hAff hRange).2.2
  let _ : UniversallyClosed (f ≫ (a F O A).imageι ≫ b F O A) := hb.symm ▸ inferInstanceAs
    (UniversallyClosed (p F))
  exact ⟨inferInstance, inferInstance, hf, hb,
    UniversallyClosed.of_comp_surjective f ((a F O A).imageι ≫ b F O A)⟩

/-- The proper surjective canonical comparison exists for the original
family using finite affine frames obtained from that same family. -/
theorem actualForgetOnlyMarkCanonical_exists_globalComparison_properSurjective
    (hRange : 2 < 2 * g) :
    ∃ D : ActualStableCanonicalFiniteFramesArbitraryBase F,
      let O (i : Fin D.size) := (D.opens i).val
      let c := actualForgetOnlyMarkCanonical_globalComparison F O D.frame D.covers
        (fun i => (D.opens i).property) hRange
      IsProper c ∧ Surjective c ∧ c ≫ b F O D.frame = p F := by
  let D := actualStableCanonicalFiniteFrames_arbitraryBase F
  exact ⟨D, actualForgetOnlyMarkCanonical_globalComparison_properSurjective F
    (fun i => (D.opens i).val) D.frame D.covers (fun i => (D.opens i).property) hRange⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y
private abbrev f := ν F y e j ≫ pullback.fst (p F) y

set_option maxRecDepth 4700 in
set_option maxHeartbeats 5100000 in
-- Identify the same original point through the generated-map image immersion.
/-- The actual two-branch rational component of the original family
maps to one unique rational point of the actual kernel image, with
the original field-valued map to the base. -/
theorem actualForgetOnlyMarkCanonical_globalComparison_badFibreImage
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    ∃! t : Spec (CommRingCat.of K) ⟶ (a F O A).image,
      r F y e j ≫ t ≫ (a F O A).imageι =
        f F y e j ≫ actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange ∧
      t ≫ (a F O A).imageι ≫ b F O A = y := by
  let _ := generatedOpenι_isIso F O A hO hAff hRange
  have hW : W F O A = ⊤ :=
    actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  have hDomain : (f F y e j) ⁻¹ᵁ W F O A = ⊤ := by rw [hW, Scheme.Hom.preimage_top]
  obtain ⟨i, z, hi, hz, ⟨t, ⟨ht, _, htY⟩, hUnique⟩⟩ :=
    actualForgetOnlyMarkBadFibre_generatedImage_contraction F y e j O A hO hGenus hBranches hDomain
  have hi' : f F y e j ≫ inv (W F O A).ι = i := by
    apply (cancel_mono (W F O A).ι).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hi.symm
  have hOver : f F y e j ≫ actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange =
      i ≫ a F O A := by
    change f F y e j ≫ inv (W F O A).ι ≫ a F O A = _
    rw [← Category.assoc, hi']
  refine ⟨t, ⟨?_, htY⟩, fun t' ht' => ?_⟩
  · rw [ht, hz, hOver]
  · have hOver' : r F y e j ≫ t' ≫ (a F O A).imageι = r F y e j ≫ z := by
      rw [ht'.1, hOver, hz]
    obtain ⟨x, _, hx, _, _⟩ :=
      actualForgetOnlyMarkBadFibre_generatedContraction F y e j O A hO hGenus hBranches hDomain
    have ht'Z : t' ≫ (a F O A).imageι = z := by
      have h := congrArg (x ≫ ·) hOver'
      simpa only [← Category.assoc, hx, Category.id_comp] using h
    have ht'I : r F y e j ≫ t' = i ≫ (a F O A).toImage := by
      apply (cancel_mono (a F O A).imageι).mp
      simpa only [Category.assoc, (a F O A).toImage_imageι, ht'Z] using hz
    exact hUnique t' ⟨ht'Z, ht'I, ht'.2⟩

end WP.AlgebraicGeometry.MarkedCurves
