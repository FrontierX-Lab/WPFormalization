import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalProjChartPinch
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchNodeNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionPointSpec
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizationSmooth

/-! The actual canonical section Proj has the original common étale node chart
at the point pinching the two retained original attachment branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))
    (D : ActualForgetOnlyMarkExceptionalChartData F y O A e j)

private abbrev N := (actualGenericStalkCoproductMap (X F y)).normalization
private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev r := ν F y ≫ q F y
private abbrev s := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (ν F y) (s F y)
private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev C := actualForgetOnlyMarkExceptionalChartRetainedOpen F y O A e j D
private abbrev U := actualZariskiLinePowerSections_nonvanishing (V F y O) (u F y O A) D.sectionPower
private abbrev c := actualZariskiLineSectionProj_nonvanishingMap (V F y O) (u F y O A)
  D.sectionPower D.positive
private abbrev P := Proj.basicOpen (G F y O A)
  (actualZariskiLineSectionRing_gradeInclusion (V F y O) (u F y O A) D.degree D.sectionPower)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5600000 in
-- Read the retained branch points in the affine normalization and transport the actual node chart.
/-- On the actual exceptional standard chart of the section Proj, the pinched retained point
carries a common original étale neighborhood with the split nodal origin. -/
theorem actualForgetOnlyMarkExceptionalProj_nodeNeighbourhood
    (hAff : ∀ i, IsAffineOpen ((⊤ : (X F y).Opens) ⊓ V F y O i))
    (hOverlap : ∀ i k, IsAffineOpen ((⊤ : (X F y).Opens) ⊓ (V F y O i ⊓ V F y O k))) :
    ∃ x : Spec (CommRingCat.of K) ⟶ (U F y O A e j D).toScheme,
      (x (IsLocalRing.closedPoint K)).val = ν F y (a F y
        (actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D (0, 0)).val) ∧
      Nonempty (NodeNeighbourhood (p F y O A)
        ((x ≫ c F y O A e j D) (IsLocalRing.closedPoint K))) := by
  let C := C F y O A e j D
  let _ : Algebra K Γ(N F y, C) := (openGroundConstants (r F y) C).hom.toAlgebra
  obtain ⟨w, hw, hPoint, E, hE, x, hx, hCompare⟩ :=
    actualForgetOnlyMarkExceptionalProjChartPinch F y O A e j D hAff hOverlap
  let f := actualRationalOpenSectionEvaluationAlg (r F y) C (w 0) (hw 0)
  let g := actualRationalOpenSectionEvaluationAlg (r F y) C (w 1) (hw 1)
  let Q := F.prestable.geometricFibres K y
  let hC := actualForgetOnlyMarkExceptionalChartRetainedOpen_isAffine F y O A e j D
  let _ : IsClosedImmersion (a F y) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst (ν F y) (s F y)))
  have hfg : f ≠ g := by
    intro he
    have hs := congrArg (fun α : Γ(N F y, C) →ₐ[K] K => Spec.map (CommRingCat.ofHom α.toRingHom)) he
    change Spec.map (CommRingCat.ofHom (actualRationalOpenSectionEvaluation C (w 0))) =
      Spec.map (CommRingCat.ofHom (actualRationalOpenSectionEvaluation C (w 1))) at hs
    rw [actualRationalOpenSectionEvaluation_spec, actualRationalOpenSectionEvaluation_spec] at hs
    let _ : IsIso C.toSpecΓ := inferInstanceAs (IsIso hC.isoSpec.hom)
    have hEq : w 0 = w 1 := (cancel_mono C.toSpecΓ).mp hs
    have hEq' := congrArg (fun γ : Spec (CommRingCat.of K) ⟶ C.toScheme =>
      (γ ≫ C.ι) (IsLocalRing.closedPoint K)) hEq
    rw [hPoint 0, hPoint 1] at hEq'
    let v := actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D
    have ha : (v (0, 1)).val = (v (1, 1)).val := (a F y).isClosedEmbedding.injective hEq'
    have hav : ((0 : Fin 2), (1 : Fin 2)) = (1, 1) := v.injective (Subtype.ext ha)
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst hav)
  have hg : Spec.algebraMap K Γ(N F y, C) = hC.fromSpec ≫ r F y := by
    change Spec.map (affineGroundConstants (r F y) C) = hC.fromSpec ≫ r F y
    rw [← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants hC,
      Spec.map_preimage]
  let _ : SmoothOfRelativeDimension 1 (r F y) :=
    actualGenericStalkNormalization_smoothOfRelativeDimension (q F y) Q.nodal e
  let _ : SmoothOfRelativeDimension 1 (Spec.algebraMap K Γ(N F y, C)) := by
    rw [hg]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (hC.fromSpec ≫ r F y))
  let _ : Smooth (Spec.algebraMap K Γ(N F y, C)) :=
    SmoothOfRelativeDimension.smooth 1 _
  let _ : Algebra.FiniteType K Γ(N F y, C) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap K Γ(N F y, C)))))
  obtain ⟨node⟩ := actualTwoRationalPointsPinch_nodeNeighbourhood f g hfg
  have hE' : E.inv ≫ (P F y O A e j D).ι ≫ p F y O A = Spec.algebraMap K (f.equalizer g) := by
    rw [← hE, Iso.inv_hom_id_assoc]
  let ι := (P F y O A e j D).ι
  let localChart := NodeNeighbourhood.transport E.symm (ι ≫ p F y O A) hE' node
  let _ : Etale localChart.toCurve := localChart.curveEtale
  refine ⟨x, hx, ⟨{
    U := localChart.U
    toCurve := localChart.toCurve ≫ ι
    toNode := localChart.toNode
    curveEtale := inferInstanceAs (Etale (localChart.toCurve ≫ ι))
    nodeEtale := localChart.nodeEtale
    point := localChart.point
    curve_point := ?_
    origin_point := localChart.origin_point
    ground_square := by rw [Category.assoc]; exact localChart.ground_square }⟩⟩
  rw [Scheme.Hom.comp_apply, localChart.curve_point]
  exact congrArg (fun φ => φ (IsLocalRing.closedPoint K)) hCompare.symm

end WP.AlgebraicGeometry.MarkedCurves
