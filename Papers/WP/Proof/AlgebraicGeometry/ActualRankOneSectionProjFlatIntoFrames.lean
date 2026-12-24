import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjInheritedNaturality

/-! The original Proj comparison under a flat affine base change is
unchanged by using independently chosen frames of the actual pulled line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [IsSeparated q]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {M : X.Modules} {N : Y.Modules} {ι κ : Type}
    (O : ι → X.Opens)
    (L : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens)
    (J : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {Z : Scheme.{0}} {A : Z.Modules} {σ : Type} (U : σ → Z.Opens)
    (B : ∀ i, A.over (U i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (U i)))
    (i j : σ) : Γ(Z, U i ⊓ U j) := actualOpenFrameTransition U B i j

local notation "sourceGrade" => actualAffineSectionRing_grade q O (coeff O L)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
-- The comparisons use three graded presentations of the same original sections.
/-- The actual comparison on a prescribed target frame system commutes with
the original flat scalar extension and source curve comparison. -/
theorem actualRankOneSectionProj_comparison_flatIntoFrames
    (hX : actualZariskiLineSectionProj_hasPositiveCover O (coeff O L))
    (hY : actualZariskiLineSectionProj_hasPositiveCover P (coeff P J)) :
    let e := actualRankOneSectionRing_flatBaseChangeIntoFrames O L P J p f b hO hP q H
    let he := actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade O L P J p f b hO hP q H
    let i := projectiveIsoOfDegreeAgreement e.toRingEquiv he ≪≫
      actualAffineSectionRing_groundProjIso p P (coeff P J)
    actualZariskiLineSectionProj_comparison P (coeff P J)
        (fun i j => (actualOpenFrameTransition P J i j).isUnit) hY ≫
      i.inv ≫ gradedProjScalarChange (S := K) sourceGrade ≫
        (actualAffineSectionRing_groundProjIso q O (coeff O L)).hom =
    f ≫ actualZariskiLineSectionProj_comparison O (coeff O L)
      (fun i j => (actualOpenFrameTransition O L i j).isUnit) hX := by
  dsimp only
  let U := fun i => f ⁻¹ᵁ O i
  let w := actualZariskiGluedLine_restrictTransition O (coeff O L) f
  let I := actualAffineSectionRing_groundProjIso p U w
  let Z := actualAffineSectionRing_groundProjIso p P (coeff P J)
  let e₀ := actualRankOneSectionRingFlatBaseChangeEquiv H O L hO
  let h₀ := actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade H O L hO
  let e₁ := actualRankOneSectionRing_groundReframePullback O L P J p f b hO hP
  let h₁ := actualRankOneSectionRing_groundReframePullback_mem_grade O L P J p f b hO hP
  let J₀ := projectiveIsoOfDegreeAgreement e₀.toRingEquiv h₀
  let J₁ := projectiveIsoOfDegreeAgreement e₁.toRingEquiv h₁
  let e := actualRankOneSectionRing_flatBaseChangeIntoFrames O L P J p f b hO hP q H
  let he := actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade O L P J p f b hO hP q H
  let Q := projectiveIsoOfDegreeAgreement e.toRingEquiv he
  have hQ : Q = J₀ ≪≫ J₁ :=
    projectiveIsoOfDegreeAgreement_trans e₀.toRingEquiv e₁.toRingEquiv h₀ h₁
  let eR := actualRankOneSectionRing_reframePullback O L P J f b hO hP
  let hR := actualRankOneSectionRing_reframePullback_mem_grade O L P J f b hO hP
  let JRaw := projectiveIsoOfDegreeAgreement eR hR
  have hJ₁ : J₁ ≪≫ Z = I ≪≫ JRaw := by
    unfold J₁ Z I JRaw actualAffineSectionRing_groundProjIso
    rw [← projectiveIsoOfDegreeAgreement_trans, ← projectiveIsoOfDegreeAgreement_trans]
    congr 1
  have hExpr : Q ≪≫ Z = J₀ ≪≫ I ≪≫ JRaw := by
    rw [hQ, Iso.trans_assoc, hJ₁]
  let hU := actualZariskiLineSectionProj_hasPositiveCover_pullback O (coeff O L) f hX
  have hReframe := actualRankOneSectionProj_comparison_reframePullback O L P J f b hO hP hU hY
  change _ ≫ (Q ≪≫ Z).inv ≫ _ = _
  rw [hExpr, Iso.trans_inv, Iso.trans_inv]
  simp only [Category.assoc]
  rw [← Category.assoc _ JRaw.inv, hReframe]
  have hScalar := actualRankOneSectionProjFlatBaseChangeIso_toSource H O L hO
  have hNatural := actualRankOneSectionProjFlatBaseChange_comparison_natural H O L hO hX
  have hScalar' :
      (actualRankOneSectionProjFlatBaseChangeIso H O L hO).hom ≫ pullback.fst _ _ ≫
          (actualAffineSectionRing_groundProjIso q O (coeff O L)).hom =
        J₀.inv ≫ gradedProjScalarChange (S := K) sourceGrade ≫
          (actualAffineSectionRing_groundProjIso q O (coeff O L)).hom := by
    rw [← Category.assoc, hScalar, Category.assoc]
    rfl
  rw [hScalar'] at hNatural
  exact hNatural

end WP.AlgebraicGeometry.MarkedCurves
