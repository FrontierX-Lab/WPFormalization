import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricExceptionalChart
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalNodeNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalChartConstantImage
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionProjNonvanishingGeneratedMap

/-! For the original marked geometric family with the exceptional rational bridge,
the original section Proj comparison carries the bridge to an actual nodal point. -/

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

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))

private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev a := pullback.fst (ν F y) (actualNodalSingularι (q F y))
private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))
omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced (X F y)]
    [AlgebraicGeometry.IsNoetherian (X F y)] [IsProper (q F y)] in
private theorem unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F y O) (u F y O A) (unit F y O A)
private abbrev dropped := Set.range (actualNormalizationComponentι (q F y) e j ≫ ν F y)

set_option maxRecDepth 4700 in
set_option maxHeartbeats 6400000 in
-- Choose the positive section of the original family and use its actual generated comparison.
/-- The original section comparison has a genuine nodal neighborhood at an original point of
the contracted bridge. -/
theorem actualForgetOnlyMarkGeometricCanonical_exceptional_hasNode
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology
      ((actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j)) ≫ q F y) 1) = 0)
    (hBranches : Nat.card (originalNormalizedSpecialPoints (q F y) e
      (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ X F y)) j) = 2)
    (hMark : (J F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e j).val) :
    ∀ z : (W F y O A).toScheme, z.val ∈ dropped F y e j →
      Nonempty (NodeNeighbourhood (p F y O A) (c F y O A z)) := by
  obtain ⟨D⟩ := actualForgetOnlyMarkGeometricCanonical_exceptionalChart
    F y O A e j hO hAff hRange hGenus hBranches hMark
  let _ : IsAffineHom (t F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  have hV (i : Fin m) : IsAffineOpen (V F y O i) := (hAff i).preimage (t F y)
  have h₀ (i : Fin m) : IsAffineOpen (⊤ ⊓ V F y O i) := by
    simpa only [top_inf_eq] using hV i
  have h₁ (i k : Fin m) : IsAffineOpen (⊤ ⊓ (V F y O i ⊓ V F y O k)) := by
    let _ : IsSeparated (terminal.from (X F y)) := by
      rw [← terminal.comp_from (q F y)]
      infer_instance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (X F y))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (X F y) hDiagonal _ _ (hV i) (hV k)
  obtain ⟨x, hx, node⟩ := actualForgetOnlyMarkExceptionalProj_nodeNeighbourhood
    F y O A e j D h₀ h₁
  let W₀ := actualZariskiLinePowerSections_nonvanishing (V F y O) (u F y O A) D.sectionPower
  let hW := actualSectionProj_nonvanishing_le_generatedOpen (V F y O) (u F y O A)
    D.sectionPower D.positive
  let z₀ := x (IsLocalRing.closedPoint K)
  let z₁ := (X F y).homOfLE hW z₀
  have hz₁ : z₁.val ∈ dropped F y e j := by
    have hval : z₁.val = z₀.val := (X F y).homOfLE_apply hW z₀
    rw [hval]
    unfold z₀
    rw [hx]
    obtain ⟨v, hv⟩ := actualForgetOnlyMarkExceptionalBranchCoordinates_exceptional F y O A e j D 0
    refine ⟨v, ?_⟩
    exact congrArg (ν F y) hv
  have h := actualSectionProj_generatedMap_nonvanishing (V F y O) (u F y O A) D.sectionPower
    D.positive (unit F y O A)
  have he := congrArg (fun a : W₀.toScheme ⟶ Proj (G F y O A) => a z₀) h
  rw [Scheme.Hom.comp_apply] at he
  intro z hz
  rw [actualForgetOnlyMarkExceptionalChart_sameImage F y O A e j D z z₁ hz hz₁]
  exact he.symm ▸ node

end WP.AlgebraicGeometry.MarkedCurves
