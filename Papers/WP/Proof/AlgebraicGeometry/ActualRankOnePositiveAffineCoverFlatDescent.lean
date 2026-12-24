import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveGenerationFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveCoverOfFibreSeparation
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The actual affine positive cover of the original rank-one line
descends from a surjective flat change of affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  {M : X.Modules} {ι : Type} [Finite ι] (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) f
private abbrev S (d : ℕ) := actualZariskiLinePowerSections O (u O F) d
private abbrev T (d : ℕ) := actualZariskiLinePowerSections (P (f := f) O) (v (f := f) O F) d
private abbrev W {d : ℕ} (s : S O F d) := actualZariskiLinePowerSections_nonvanishing O (u O F) s
private abbrev V {d : ℕ} (t : T (f := f) O F d) :=
  actualZariskiLinePowerSections_nonvanishing (P (f := f) O) (v (f := f) O F) t

include H

set_option maxHeartbeats 1800000 in
-- The actual comparison in the original frames gives a Cartesian left square.
/-- Under surjective flat affine scalar change, an affine positive cover
of the actual pulled line produces one for the original proper scheme. -/
theorem actualRankOneSectionProj_affinePositiveCover_of_surjectiveFlatBaseChange
    [Module.Flat R K] [IsProper q] (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hSurj : Function.Surjective f)
    (hCov : ∀ y : Y, ∃ (d : ℕ) (_ : 0 < d) (t : T (f := f) O F d),
      IsAffineOpen (V (f := f) O F t) ∧ y ∈ V (f := f) O F t) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : S O F d),
      IsAffineOpen (W O F s) ∧ x ∈ W O F s := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  let : IsAffineHom f := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let : Y.IsSeparated := ⟨by
    rw [← terminal.comp_from p]
    infer_instance⟩
  let U := P (f := f) O
  let w := v (f := f) O F
  have hU (i) : IsAffineOpen (⊤ ⊓ U i) := by
    rw [top_inf_eq]
    exact (hAff i).preimage f
  have hUU (i j) : IsAffineOpen (⊤ ⊓ (U i ⊓ U j)) := by
    rw [top_inf_eq]
    exact ((hAff i).preimage f).inf ((hAff j).preimage f)
  let hu (i j) := (actualOpenFrameTransition O F i j).isUnit
  let hw (i j) := (hu i j).map (f.app (O i ⊓ O j)).hom
  have hGen : actualZariskiLineSectionProj_hasPositiveCover O (u O F) := by
    intro x
    obtain ⟨y, rfl⟩ := hSurj x
    obtain ⟨d, hd, t, -, ht⟩ := hCov y
    obtain ⟨s, hs⟩ := actualRankOnePowerSections_exists_nonvanishing_of_flatBaseChange
      H O F hO t ht
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
    exact ⟨d, hd, s, i, hi⟩
  let hGen' := actualZariskiLineSectionProj_hasPositiveCover_pullback O (u O F) f hGen
  let c := actualZariskiLineSectionProj_comparison O (u O F) hu hGen
  let c' := actualZariskiLineSectionProj_comparison U w hw hGen'
  let : IsIso c' :=
    actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover U w hU hUU hw p hCov
  let E := actualAffineSectionRing_groundProjIso q O (u O F)
  let E' := actualAffineSectionRing_groundProjIso p U w
  let r := gradedProjToCoefficients (actualAffineSectionRing_grade q O (u O F))
  let r' := gradedProjToCoefficients (actualAffineSectionRing_grade p U w)
  let J := actualRankOneSectionProjFlatBaseChangeIso H O F hO
  let C := c ≫ E.inv
  let C' := c' ≫ E'.inv ≫ J.hom
  have hE : E.inv ≫ r =
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade O (u O F)) ≫
        Spec.map (affineGroundConstantsTop q) := by
    have h := actualAffineSectionRing_groundProjIso_toBase q O (u O F)
    change E.hom ≫ _ = r at h
    rw [← h, Iso.inv_hom_id_assoc]
  have hC : C ≫ r = q := by
    change (c ≫ E.inv) ≫ r = q
    rw [Category.assoc, hE, ← Category.assoc, actualZariskiLineSectionProj_comparison_over]
    unfold affineGroundConstantsTop
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hE' : E'.inv ≫ r' =
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade U w) ≫
        Spec.map (affineGroundConstantsTop p) := by
    have h := actualAffineSectionRing_groundProjIso_toBase p U w
    change E'.hom ≫ _ = r' at h
    rw [← h, Iso.inv_hom_id_assoc]
  have hC' : C' ≫ pullback.snd r b = p := by
    have h := actualRankOneSectionProjFlatBaseChangeIso_toBase H O F hO
    change J.hom ≫ pullback.snd r b = r' at h
    change (c' ≫ E'.inv ≫ J.hom) ≫ pullback.snd r b = p
    rw [Category.assoc, Category.assoc, h, hE', ← Category.assoc,
      actualZariskiLineSectionProj_comparison_over]
    unfold affineGroundConstantsTop
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hfst : C' ≫ pullback.fst r b = f ≫ C := by
    apply (cancel_mono E.hom).mp
    simp only [C', C, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact actualRankOneSectionProjFlatBaseChange_comparison_natural H O F hO hGen
  have hOuter : IsPullback (C' ≫ pullback.snd r b) f b (C ≫ r) := by
    rw [hC', hC]
    exact H.flip
  have hCart : IsPullback C' f (pullback.fst r b) C :=
    hOuter.of_right hfst (IsPullback.of_hasPullback r b).flip
  let : IsIso C' := by
    dsimp [C']
    infer_instance
  have hCi : Function.Injective C := by
    intro x x' hx
    obtain ⟨y, hy⟩ := hSurj x
    let z := C' y
    have hz : (pullback.fst r b) z = C x' := by
      have e := congrArg (fun m : Y ⟶ _ => m y) hfst
      change (pullback.fst r b) z = C (f y) at e
      rw [hy, hx] at e
      exact e
    obtain ⟨y', hy', hy'x⟩ := Scheme.exists_preimage_of_isPullback hCart z x' hz
    have he : y' = y := C'.homeomorph.injective hy'
    change f y' = x' at hy'x
    rw [he, hy] at hy'x
    exact hy'x
  have hci : Function.Injective c := fun x x' h => hCi (congrArg E.inv h)
  apply actualZariskiLineSectionProj_affinePositiveCover_of_fibreSeparation O (u O F) q hu hGen
  intro x y _ hxy
  obtain ⟨D, hD, h⟩ := exists_isOpen_xor_mem (fun e => hxy (hci e))
  let U₀ : (Proj (actualZariskiLineSectionRing_grade O (u O F))).Opens := ⟨D, hD⟩
  rcases h with h | h
  · obtain ⟨d, hd, s, hs, hL⟩ := actualZariskiLineSectionProj_positive_basis O (u O F)
      (V := U₀) h.1
    refine ⟨d, hd, s, ?_⟩
    rw [← actualZariskiLineSectionProj_comparison_preimage O (u O F) s hd hu hGen]
    exact fun e => h.2 (hL (e.mp hs))
  · obtain ⟨d, hd, s, hs, hL⟩ := actualZariskiLineSectionProj_positive_basis O (u O F)
      (V := U₀) h.1
    refine ⟨d, hd, s, ?_⟩
    rw [← actualZariskiLineSectionProj_comparison_preimage O (u O F) s hd hu hGen]
    exact fun e => h.2 (hL (e.mpr hs))

end WP.AlgebraicGeometry.MarkedCurves
