import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteCoefficientRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAffineCoverCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapIsoDescent

/-! A smooth scalar extension makes an existing finitely presented scheme
smooth at a later actual finite-coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev coefficientDiagram := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec
private abbrev coefficientLimit := affineFiniteCoefficientSchemeCone K R

private def refine_originalComparison {Y : Scheme.{0}} {w z : Finset R}
    (u : op z ⟶ op w) (p : Y ⟶ stageSpec K R w) :
    pullback (baseMap K R z) (pullback.fst ((coefficientDiagram K R).map u) p) ≅
      pullback (baseMap K R w) p :=
  pullbackRightPullbackFstIso ((coefficientDiagram K R).map u) p (baseMap K R z) ≪≫
    pullback.congrHom ((coefficientLimit K R).w u) rfl

private theorem congrHom_preserves_fst {X Y S : Scheme.{0}}
    {a b : X ⟶ S} (p : Y ⟶ S) (h : a = b) :
    (pullback.congrHom h (rfl : p = p)).hom ≫ pullback.fst b p = pullback.fst a p := by
  subst b
  simp [pullback.congrHom]

private theorem refine_originalComparison_fst {Y : Scheme.{0}} {w z : Finset R}
    (u : op z ⟶ op w) (p : Y ⟶ stageSpec K R w) :
    (refine_originalComparison K R u p).hom ≫ pullback.fst (baseMap K R w) p =
      pullback.fst (baseMap K R z) (pullback.fst ((coefficientDiagram K R).map u) p) := by
  let f := (coefficientDiagram K R).map u
  have h : baseMap K R z ≫ f = baseMap K R w := (coefficientLimit K R).w u
  have H := congrHom_preserves_fst p h
  change ((pullbackRightPullbackFstIso f p (baseMap K R z)).hom ≫
    (pullback.congrHom h (rfl : p = p)).hom) ≫ pullback.fst (baseMap K R w) p = _
  rw [Category.assoc]
  exact (congrArg ((pullbackRightPullbackFstIso f p (baseMap K R z)).hom ≫ ·) H).trans
    (pullbackRightPullbackFstIso_hom_fst f p (baseMap K R z))

/-- Smoothness of the actual scalar extension of a fixed finitely presented
coefficient model is witnessed on some actual later scalar extension of
that same model. The refinement leaves the underlying comparison fixed. -/
theorem exists_actualSmoothFiniteCoefficientRefinement
    {w : Finset R} {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R w)
    [IsAffine Y] [LocallyOfFinitePresentation p]
    [Smooth (pullback.fst (baseMap K R w) p)] :
    ∃ (z : Finset R) (v : op z ⟶ op w),
      Smooth (pullback.fst ((coefficientDiagram K R).map v) p) := by
  let D := coefficientDiagram K R
  let q := pullback.fst (baseMap K R w) p
  let _ : IsAffineHom p := inferInstance
  let _ : IsAffineHom q := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom p)
  let _ : IsAffine (pullback (baseMap K R w) p) := isAffine_of_isAffineHom q
  obtain ⟨s, Z, r, hAff, hSmooth, E₀, hE₀⟩ :=
    exists_actualSmoothAffineFiniteCoefficientSchemeModel (K := K) q
  let E := E₀ ≪≫ pullbackSymmetry r (baseMap K R s)
  have hE : E.hom ≫ pullback.fst (baseMap K R s) r = q := by
    simp [E, hE₀]
  let _ : IsAffine Z := hAff
  let _ : Smooth r := hSmooth
  let _ : IsAffineHom r := inferInstance
  let i := IsCofiltered.min (op w) (op s)
  let u : i ⟶ op w := IsCofiltered.minToLeft _ _
  let v : i ⟶ op s := IsCofiltered.minToRight _ _
  let p' := pullback.fst (D.map u) p
  let r' := pullback.fst (D.map v) r
  let q' := baseMap K R i.unop
  let Ep := refine_originalComparison K R u p
  let Er := refine_originalComparison K R v r
  let E' := Ep ≪≫ E ≪≫ Er.symm
  have hEp : Ep.hom ≫ pullback.fst (baseMap K R w) p = pullback.fst q' p' :=
    refine_originalComparison_fst K R u p
  have hEr : Er.hom ≫ pullback.fst (baseMap K R s) r = pullback.fst q' r' :=
    refine_originalComparison_fst K R v r
  have hInv : Er.inv ≫ pullback.fst q' r' = pullback.fst (baseMap K R s) r := by
    exact (congrArg (Er.inv ≫ ·) hEr.symm).trans (Iso.inv_hom_id_assoc Er _)
  have hE' : E'.hom ≫ pullback.fst q' r' = pullback.fst q' p' := by
    simp only [E', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hInv, hE]
    exact hEp
  let _ : QuasiCompact p' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact p)
  let _ : QuasiSeparated p' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiSeparated p)
  let _ : LocallyOfFinitePresentation p' :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
  let _ : Smooth r' := MorphismProperty.pullback_fst _ _ (inferInstance : Smooth r)
  let _ : QuasiCompact r' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact r)
  let _ : QuasiSeparated r' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiSeparated r)
  let z := i.unop
  obtain ⟨j, M, hM, _⟩ := exists_actualBaseChangedOverlapIso_at_finiteStage
    (stages K R z) (toStage K R z) p' r' (stageCone K R z) (baseMap K R z)
    (stageCone_base K R z) (stageCone_isLimit K R z) E' hE'
  let f := (toStage K R z).app j
  have hSm : Smooth (pullback.fst f p') := by
    rw [← hM]
    infer_instance
  refine ⟨j.left.unop, j.hom ≫ u, ?_⟩
  have hMap : D.map (j.hom ≫ u) = f ≫ D.map u := D.map_comp _ _
  let P := pullbackRightPullbackFstIso (D.map u) p f ≪≫ pullback.congrHom hMap.symm rfl
  apply (MorphismProperty.cancel_left_of_respectsIso @Smooth P.hom _).mp
  change Smooth (P.hom ≫ pullback.fst (D.map (j.hom ≫ u)) p)
  have hProj : P.hom ≫ pullback.fst (D.map (j.hom ≫ u)) p = pullback.fst f p' := by
    simp [P, pullback.congrHom, p']
  rwa [hProj]

end WP.AlgebraicGeometry.MarkedCurves
