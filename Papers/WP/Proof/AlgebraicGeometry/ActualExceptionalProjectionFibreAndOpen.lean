import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalChartConstantImage
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalComparisonOutside

/-! The exceptional fibre and its open complement on the actual geometric section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections WP.Geometry.Prestable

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

private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev π := actualNormalizationComponentι (q F y) e j ≫ ν F y
private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F y O) (u F y O A) (unit F y O A)


private abbrev marked := (cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K)

set_option maxHeartbeats 2100000 in
-- Compare the actual maps out of the normalization and the reduced component.
omit [IsAlgClosed K] in
private theorem exceptional_range : Set.range (π F y e j) = (e j).val := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F y)
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  rw [π, actualNormalizationComponentι_comp_normalization]
  change Set.range (i ∘ v) = _
  rw [Set.range_comp, v.surjective.range_eq, Set.image_univ, hi]

include D in
set_option maxRecDepth 5200 in
set_option maxHeartbeats 6200000 in
-- Compare points through the generated open and use the original off-component chart.
/-- The fibre of the old mark is exactly its exceptional component, and at every
other image point the map on the whole original curve is locally an open immersion. -/
theorem actualExceptionalProjection_fibre_and_open
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hMark : marked F y ∈ (e j).val)
    (hW : W F y O A = ⊤) (b : X F y ⟶ Proj (G F y O A))
    (hb : (W F y O A).ι ≫ b = c F y O A) :
    (∀ x : X F y, b x = b (marked F y) ↔ x ∈ (e j).val) ∧
    ∀ x : X F y, b x ≠ b (marked F y) →
      ∃ T : (X F y).Opens, x ∈ T ∧ IsOpenImmersion (T.ι ≫ b) := by
  let L (x : X F y) : (W F y O A).toScheme := ⟨x, by
    rw [hW]
    trivial⟩
  have hL (x : X F y) : c F y O A (L x) = b x := by
    rw [← hb]
    rfl
  have hm : (L (marked F y)).val ∈ Set.range (π F y e j) :=
    (exceptional_range F y e j).symm ▸ hMark
  have fibre (x : X F y) : b x = b (marked F y) ↔ x ∈ (e j).val := by
    rw [← exceptional_range F y e j, ← hL x, ← hL (marked F y)]
    refine ⟨fun h => ?_, fun hx => ?_⟩
    · by_contra hn
      have heq := actualForgetOnlyMarkGeometricCanonicalComparison_singletonFibre_offBadComponent
        F y O A e j hO hAff hRange hMark (unit F y O A) (L x) (L (marked F y)) hn h
      have hxm : x = marked F y := congrArg Subtype.val heq
      exact hn (hxm.symm ▸ hm)
    · exact actualForgetOnlyMarkExceptionalChart_sameImage F y O A e j D
        (L x) (L (marked F y)) hx hm
  refine ⟨fibre, ?_⟩
  intro x hx
  have hn : x ∉ Set.range (π F y e j) := by
    rw [exceptional_range F y e j]
    exact fun h => hx ((fibre x).mpr h)
  obtain ⟨T, U, a, E, _, ht, _, ha, he, _⟩ :=
    actualForgetOnlyMarkGeometricCanonicalComparison_openChart_offBadComponent
      F y O A e j hO hAff hRange hMark x hn
  refine ⟨T, ht, ?_⟩
  have hChart : T.ι ≫ b = E.hom ≫ U.ι := by
    rw [← ha, Category.assoc, hb]
    exact he.symm
  rw [hChart]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
