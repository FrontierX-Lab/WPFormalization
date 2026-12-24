import Papers.WP.Proof.AlgebraicGeometry.ActualHighPieceChartNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingHighPieceScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange

/-! Comparison with the first projection using only sufficiently high powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Graded Opposite TopologicalSpace
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem changeRingMap {R S A B : Type} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra S B] {G : ℕ → Submodule R A}
    {H : ℕ → Submodule S B} [GradedRing G] [GradedRing H] {f g : G →+*ᵍ H}
    {b : Proj H ⟶ Proj G} (hf : ActualProjOnAway f b) (he : ∀ x, f x = g x) :
    ActualProjOnAway g b := by
  rw [← GradedRingHom.ext he]
  exact hf

private theorem fourMaps {R S T U V A B C D E : Type}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra S B] [Algebra T C] [Algebra U D] [Algebra V E]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule S B} {I : ℕ → Submodule T C}
    {J : ℕ → Submodule U D} {L : ℕ → Submodule V E}
    [GradedRing G] [GradedRing H] [GradedRing I] [GradedRing J] [GradedRing L]
    {f : G →+*ᵍ H} {g : H →+*ᵍ I} {k : I →+*ᵍ J} {l : J →+*ᵍ L} {m : G →+*ᵍ L}
    {hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f}
    {hg : HomogeneousIdeal.irrelevant I ≤ (HomogeneousIdeal.irrelevant H).map g}
    {n : ℕ}
    {hk : ∀ d, n ≤ d → Function.Surjective
      (fun x : I d => (⟨k x, k.map_mem x.property⟩ : J d))}
    {hl : HomogeneousIdeal.irrelevant L ≤ (HomogeneousIdeal.irrelevant J).map l}
    (he : ∀ x, l (k (g (f x))) = m x) :
    ActualProjOnAway m (Proj.map l hl ≫ gradedProjMapOfHighPieces k n hk ≫
      Proj.map g hg ≫ Proj.map f hf) :=
  changeRingMap (ActualProjOnAway.comp (actualProjOnAway_map l hl)
    (ActualProjOnAway.comp (actualProjOnAway_highPieces k n hk)
      (ActualProjOnAway.comp (actualProjOnAway_map g hg) (actualProjOnAway_map f hf)))) he

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (a : Y ⟶ X)
    (H : IsPullback a p q (Spec.algebraMap R K))
    {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev V (i : ι) := a ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) a
private abbrev G := actualAffineSectionRing_grade q O (u O F)
private abbrev G' := actualAffineSectionRing_grade p (V a O) (v a O F)
private abbrev N (d : ℕ) := actualZariskiGluedLine O (fun i j => u O F i j ^ d)
private abbrev N' (d : ℕ) := actualZariskiGluedLine (V a O) (fun i j => v a O F i j ^ d)

private abbrev tensorSections (hO : iSup O = ⊤) (d : ℕ) :=
  actualGroundPullbackSectionTensor q p a H.w (N O F d) (N' a O F d)
    (actualZariskiLinePower_pullbackIso O F a hO d).hom ⊤

set_option maxRecDepth 5700 in
set_option maxHeartbeats 4200000 in
-- Compare maps of fractions without assuming surjectivity in small degrees.
/-- On inverse-image frames, the comparison to the literal section Proj
is natural for any change preserving the high pieces. -/
theorem actualAffineSectionProjIsoOfHighPieceScalarChange_natural
    (hO : iSup O = ⊤) (n : ℕ)
    (h : ∀ d, n ≤ d → Function.Bijective (tensorSections q p a H O F hO d))
    (hX : actualZariskiLineSectionProj_hasPositiveCover O (u O F)) :
    actualZariskiLineSectionProj_comparison (V a O) (v a O F)
        (fun i j => (actualOpenFrameTransition O F i j).isUnit.map (a.app (O i ⊓ O j)).hom)
        (actualZariskiLineSectionProj_hasPositiveCover_pullback O (u O F) a hX) ≫
      (actualAffineSectionRing_groundProjIso p (V a O) (v a O F)).inv ≫
      (actualAffineSectionProjIsoOfHighPieceScalarChange q p a H O F hO n h).hom ≫
        pullback.fst _ _ ≫ (actualAffineSectionRing_groundProjIso q O (u O F)).hom =
    a ≫ actualZariskiLineSectionProj_comparison O (u O F)
        (fun i j => (actualOpenFrameTransition O F i j).isUnit) hX := by
  refine actualZariskiLineSectionProj_comparison_onAway O (u O F) a _ ?_ _ hX
  unfold actualAffineSectionProjIsoOfHighPieceScalarChange
  rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst_assoc]
  unfold gradedProjScalarChange actualAffineSectionRing_groundProjIso
  simp only [projectiveIsoOfDegreeAgreement, asIso_hom]
  refine fourMaps ?_
  intro x
  change actualAffineSectionRing_tensorMap q O (u O F) p a H ((1 : K) ⊗ₜ[R] x) =
    actualZariskiLineSectionRing_pullback O (u O F) a x
  rw [actualAffineSectionRing_tensorMap_tmul, one_smul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
