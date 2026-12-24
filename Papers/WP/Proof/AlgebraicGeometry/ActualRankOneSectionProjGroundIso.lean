import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIso

/-! An actual total-scheme isomorphism respects rank-one Proj reconstruction
with the original affine ground on each scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem projIso_eq_of_ringEq {B C σ τ : Type}
    [CommRing B] [CommRing C] [SetLike σ B] [AddSubgroupClass σ B]
    [SetLike τ C] [AddSubgroupClass τ C]
    {U : ℕ → σ} {V : ℕ → τ} [GradedRing U] [GradedRing V]
    (e f : B ≃+* C) (he : ∀ n x, e x ∈ V n ↔ x ∈ U n)
    (hf : ∀ n x, f x ∈ V n ↔ x ∈ U n) (h : e = f) :
    projectiveIsoOfDegreeAgreement e he = projectiveIsoOfDegreeAgreement f hf := by
  subst f
  rfl

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of R))
    {M : X.Modules} {N : Y.Modules} {ι κ : Type}
    (O : ι → X.Opens)
    (L : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens)
    (J : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (f : Y ⟶ X) [IsIso f]
    (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hf : f ≫ q = p)

private abbrev coeff {Z : Scheme.{0}} {A : Z.Modules} {σ : Type} (U : σ → Z.Opens)
    (B : ∀ i, A.over (U i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (U i)))
    (i j : σ) : Γ(Z, U i ⊓ U j) := actualOpenFrameTransition U B i j

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- The raw comparison and affine ground comparison have the same original ring maps.
/-- Reconstruction using the actual original affine coefficients
commutes with any given isomorphism of the total schemes and pulled lines. -/
theorem actualRankOneSectionProj_comparison_groundIsoOfTotalIso
    (hX : actualZariskiLineSectionProj_hasPositiveCover O (coeff O L))
    (hY : actualZariskiLineSectionProj_hasPositiveCover P (coeff P J)) :
    let e := actualRankOneSectionRing_groundIsoOfTotalIso O L P J q p f b hO hP hf
    let he := actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade O L P J q p f b hO hP hf
    actualZariskiLineSectionProj_comparison P (coeff P J)
        (fun i j => (actualOpenFrameTransition P J i j).isUnit) hY ≫
      (actualAffineSectionRing_groundProjIso p P (coeff P J)).inv ≫
        (projectiveIsoOfDegreeAgreement e.toRingEquiv he).inv =
      f ≫ actualZariskiLineSectionProj_comparison O (coeff O L)
          (fun i j => (actualOpenFrameTransition O L i j).isUnit) hX ≫
        (actualAffineSectionRing_groundProjIso q O (coeff O L)).inv := by
  dsimp only
  let Q := projectiveIsoOfDegreeAgreement
    (actualRankOneSectionRing_groundIsoOfTotalIso O L P J q p f b hO hP hf).toRingEquiv
    (actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade O L P J q p f b hO hP hf)
  let E := projectiveIsoOfDegreeAgreement (actualRankOneSectionRing_isoOfTotalIso O L P J f b hO hP)
    (actualRankOneSectionRing_isoOfTotalIso_mem_grade O L P J f b hO hP)
  let I := actualAffineSectionRing_groundProjIso q O (coeff O L)
  let Z := actualAffineSectionRing_groundProjIso p P (coeff P J)
  have hIso : Q ≪≫ Z = I ≪≫ E := by
    unfold Q Z I E actualAffineSectionRing_groundProjIso
    rw [← projectiveIsoOfDegreeAgreement_trans, ← projectiveIsoOfDegreeAgreement_trans]
    apply projIso_eq_of_ringEq
    exact RingEquiv.ext fun _ => rfl
  have hInv : Z.inv ≫ Q.inv = E.inv ≫ I.inv := congrArg Iso.inv hIso
  change _ ≫ Z.inv ≫ Q.inv = _
  rw [hInv, ← Category.assoc,
    actualRankOneSectionProj_comparison_isoOfTotalIso O L P J f b hO hP hX hY, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
