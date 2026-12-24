import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenAffineComparisonRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection

/-! A genuine dense affine refinement detects the actual common-open
canonical comparison between the original affine frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B : CommRingCat.{0}} {X Y S : Scheme.{0}}
  (f : Y ⟶ X) (i : S ⟶ Y) (k : Spec A ⟶ S) (l : Spec B ⟶ Spec A)
  [IsSchemeTheoreticallyDominant l] [QuasiCompact l]
  {MF : X.Modules} {MG : Y.Modules} {MH : S.Modules}
  (EF : (Scheme.Modules.pullback (i ≫ f)).obj MF ≅ MH)
  (EG : (Scheme.Modules.pullback i).obj MG ≅ MH)
  {P Q : (Spec A).Modules} {P' Q' : (Spec B).Modules}
  (p : SheafOfModules.unit (Spec A).ringCatSheaf ≅ P)
  (q : SheafOfModules.unit (Spec A).ringCatSheaf ≅ Q)
  (R₁ : (Scheme.Modules.pullback (k ≫ i ≫ f)).obj MF ≅ P)
  (R₂ : (Scheme.Modules.pullback (k ≫ i)).obj MG ≅ Q)
  (S₁ : (Scheme.Modules.pullback ((l ≫ k) ≫ i ≫ f)).obj MF ≅ P')
  (S₂ : (Scheme.Modules.pullback ((l ≫ k) ≫ i)).obj MG ≅ Q')
  (E₁ : (Scheme.Modules.pullback l).obj P ≅ P')
  (E₂ : (Scheme.Modules.pullback l).obj Q ≅ Q')

set_option maxRecDepth 2550 in
set_option maxHeartbeats 3100000 in
-- Transport each actual readout through the refinement and use dense detection in the original frames.
include p q in
/-- On an actual common-open affine chart, a genuine dense affine
refinement detects the whole-line comparison in its original frames. -/
theorem actualCommonOpenAffineComparison_detects_denseRefinement
    (h₁ : ((Scheme.Modules.pullbackComp l (k ≫ i ≫ f)).app MF).symm ≪≫
      (Scheme.Modules.pullback l).mapIso R₁ ≪≫ E₁ = S₁)
    (h₂ : ((Scheme.Modules.pullbackComp l (k ≫ i)).app MG).symm ≪≫
      (Scheme.Modules.pullback l).mapIso R₂ ≪≫ E₂ = S₂)
    (β : P ⟶ Q) (β' : P' ⟶ Q')
    (hβ : (Scheme.Modules.pullback l).map β ≫ E₂.hom = E₁.hom ≫ β')
    (hRef : S₁.inv ≫ (actualCommonOpenAffineComparison f i (l ≫ k) EF EG).hom ≫ S₂.hom = β') :
    R₁.inv ≫ (actualCommonOpenAffineComparison f i k EF EG).hom ≫ R₂.hom = β := by
  let F := Scheme.Modules.pullback l
  let U : Unit → (Spec A).Opens := fun _ ↦ ⊤
  have hU : iSup U = ⊤ := by simp [U]
  apply actualSchematicallyDominant_detects_framedModuleMaps l P Q U hU
    (fun j ↦ (unitPullbackIso (U j).ι).symm ≪≫ (Scheme.Modules.pullback (U j).ι).mapIso p)
    (fun j ↦ (unitPullbackIso (U j).ι).symm ≪≫ (Scheme.Modules.pullback (U j).ι).mapIso q)
  apply (cancel_mono E₂.hom).1
  let D := actualCommonOpenAffineComparison f i k EF EG
  let D' := actualCommonOpenAffineComparison f i (l ≫ k) EF EG
  let A₁ := (Scheme.Modules.pullbackComp l (k ≫ i ≫ f)).app MF
  let A₂ := (Scheme.Modules.pullbackComp l (k ≫ i)).app MG
  have hD : A₁.inv ≫ F.map D.hom ≫ A₂.hom = D'.hom := by
    have h := congrArg Iso.hom (actualCommonOpenAffineComparison_refine f i k l EF EG)
    exact h
  have hD' : F.map D.hom ≫ A₂.hom = A₁.hom ≫ D'.hom := by
    rw [← hD, Iso.hom_inv_id_assoc]
  have hR : F.map R₂.hom ≫ E₂.hom = A₂.hom ≫ S₂.hom := by
    have he := congrArg Iso.hom h₂
    change A₂.inv ≫ F.map R₂.hom ≫ E₂.hom = S₂.hom at he
    rw [← he, Iso.hom_inv_id_assoc]
  have hL : F.map R₁.inv ≫ A₁.hom = E₁.hom ≫ S₁.inv := by
    have he := congrArg Iso.inv h₁
    change E₁.inv ≫ F.map R₁.inv ≫ A₁.hom = S₁.inv at he
    calc
      _ = E₁.hom ≫ E₁.inv ≫ F.map R₁.inv ≫ A₁.hom := (Iso.hom_inv_id_assoc E₁ _).symm
      _ = _ := congrArg (E₁.hom ≫ ·) he
  change F.map (R₁.inv ≫ D.hom ≫ R₂.hom) ≫ E₂.hom = F.map β ≫ E₂.hom
  calc
    _ = F.map R₁.inv ≫ F.map D.hom ≫ (F.map R₂.hom ≫ E₂.hom) := by
      simp only [F.map_comp, Category.assoc]
    _ = F.map R₁.inv ≫ (F.map D.hom ≫ A₂.hom) ≫ S₂.hom := by
      rw [hR]
      simp only [Category.assoc (obj := (Spec B).Modules)]
    _ = (F.map R₁.inv ≫ A₁.hom) ≫ D'.hom ≫ S₂.hom := by
      rw [hD']
      simp only [Category.assoc (obj := (Spec B).Modules)]
    _ = E₁.hom ≫ (S₁.inv ≫ D'.hom ≫ S₂.hom) := by
      rw [hL]
      simp only [Category.assoc (obj := (Spec B).Modules)]
    _ = _ := by rw [hRef, hβ]

end WP.AlgebraicGeometry.MarkedCurves
