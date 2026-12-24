import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenPullbackSections
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! The actual affine common-open comparison reads through a further
actual affine refinement by the original pullback comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B : CommRingCat.{0}} {X Y S : Scheme.{0}}
  (f : Y ⟶ X) (i : S ⟶ Y) (k : Spec A ⟶ S) (l : Spec B ⟶ Spec A)
  {MF : X.Modules} {MG : Y.Modules} {MH : S.Modules}
  (EF : (Scheme.Modules.pullback (i ≫ f)).obj MF ≅ MH)
  (EG : (Scheme.Modules.pullback i).obj MG ≅ MH)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2300000 in
-- The two pullback comparisons paste through the common original sheaf isomorphism.
/-- Pulling the genuine common-open comparison to a further affine
refinement gives the comparison along their actual composite. -/
theorem actualCommonOpenAffineComparison_refine :
    ((Scheme.Modules.pullbackComp l (k ≫ i ≫ f)).app MF).symm ≪≫
      (Scheme.Modules.pullback l).mapIso (actualCommonOpenAffineComparison f i k EF EG) ≪≫
      (Scheme.Modules.pullbackComp l (k ≫ i)).app MG =
    actualCommonOpenAffineComparison f i (l ≫ k) EF EG := by
  let p := i ≫ f
  let P := Scheme.Modules.pullback l
  let J := EF ≪≫ EG.symm
  let iF := (Scheme.Modules.pullbackComp k p).app MF
  let iG := (Scheme.Modules.pullbackComp k i).app MG
  let jF := (Scheme.Modules.pullbackComp l (k ≫ p)).app MF
  let jG := (Scheme.Modules.pullbackComp l (k ≫ i)).app MG
  let aF := (Scheme.Modules.pullbackComp l k).app ((Scheme.Modules.pullback p).obj MF)
  let aG := (Scheme.Modules.pullbackComp l k).app ((Scheme.Modules.pullback i).obj MG)
  let bF := (Scheme.Modules.pullbackComp (l ≫ k) p).app MF
  let bG := (Scheme.Modules.pullbackComp (l ≫ k) i).app MG
  have hF : P.mapIso iF ≪≫ jF = aF ≪≫ bF := by
    apply Iso.ext
    exact pullbackComp_assoc l k p MF
  have hG : P.mapIso iG ≪≫ jG = aG ≪≫ bG := by
    apply Iso.ext
    exact pullbackComp_assoc l k i MG
  have hn : ((Scheme.Modules.pullback k) ⋙ P).mapIso J ≪≫ aG =
      aF ≪≫ (Scheme.Modules.pullback (l ≫ k)).mapIso J := by
    apply Iso.ext
    exact (Scheme.Modules.pullbackComp l k).hom.naturality J.hom
  have hInv : jF.symm ≪≫ (P.mapIso iF).symm = bF.symm ≪≫ aF.symm := congrArg Iso.symm hF
  change jF.symm ≪≫ P.mapIso (iF.symm ≪≫ (Scheme.Modules.pullback k).mapIso J ≪≫ iG) ≪≫ jG =
    bF.symm ≪≫ (Scheme.Modules.pullback (l ≫ k)).mapIso J ≪≫ bG
  rw [P.mapIso_trans, P.mapIso_trans]
  have hSymm : P.mapIso iF.symm = (P.mapIso iF).symm := rfl
  rw [hSymm]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc jF.symm (P.mapIso iF).symm, hInv]
  simp only [Iso.trans_assoc, hG]
  rw [← Iso.trans_assoc (P.mapIso ((Scheme.Modules.pullback k).mapIso J)) aG]
  change bF.symm ≪≫ aF.symm ≪≫ (((Scheme.Modules.pullback k) ⋙ P).mapIso J ≪≫ aG) ≪≫ bG = _
  rw [hn]
  simp only [Iso.trans_assoc]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
