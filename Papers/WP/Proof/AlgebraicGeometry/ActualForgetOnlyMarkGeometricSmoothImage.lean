import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite

/-! A smooth image of the forgotten point rules out the exceptional bridge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [CharZero K] [IsAlgClosed K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y
private abbrev σ := (J F y).prestable.marks
private abbrev xMark := σ F y 0 (IsLocalRing.closedPoint K)

variable {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))

private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev Y := Proj (G F y O A)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F y O) (u F y O A) (unit F y O A)

private abbrev v {Z : Scheme.{0}} (C : IrreducibleComponent Z) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent C) ≫
    actualReducedCurveComponentι C
private abbrev noMarks (Z : Scheme.{0}) := (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ Z))

omit [IsAlgClosed K] in
private theorem exceptional_range :
    Set.range (actualNormalizationComponentι (q F y) e j ≫
      (actualGenericStalkCoproductMap (X F y)).fromNormalization) = (e j).val := by
  rw [actualNormalizationComponentι_comp_normalization]
  let i := actualReducedCurveComponentι (e j)
  let d := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective d := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F y)
  change Set.range (i ∘ d) = _
  rw [Set.range_comp, d.surjective.range_eq, Set.image_univ]
  change Set.range (actualReducedCurveComponentι (e j)) = _
  rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7600000 in
-- Compare the normalized special points with the actual étale origin on the target.
/-- At a smooth image no component can be a two-branch rational bridge. -/
theorem actualForgetOnlyMarkGeometricCanonical_positive_of_smoothImage
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    [LocallyOfFiniteType (p F y O A)] (z : (W F y O A).toScheme) (hz : z.val = xMark F y)
    (hs : SmoothAt (p F y O A) (c F y O A z)) :
    2 < 2 * Module.finrank K (nativeStructureCohomology (v (e j) ≫ q F y) 1) +
      Nat.card (originalNormalizedSpecialPoints (q F y) e (noMarks (X F y)) j) := by
  let Q := F.prestable.geometricFibres K y
  let _ : ConnectedSpace ↥(X F y) :=
    actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
  let _ : Finite (MarkedFamilyIso (q F y) (q F y) (σ F y) (σ F y)) := F.stable K y
  let x := xMark F y
  let D : IrreducibleComponent (X F y) :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hx : x ∈ D.val := mem_irreducibleComponent
  have hSmooth := (actualStableFieldMark_lift_on_normalizedComponent (J F y) 0 D hx).2
  have hAlt := actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark (q F y) e j
    (σ F y) (J F y).prestable.section_eq Q.nodal Q.dimension.le hSmooth hRange Q.genus
  rcases hAlt with h | ⟨hg, hb, hm⟩
  · unfold v
    rw [Category.assoc]
    exact h
  have hZero : Module.finrank K (nativeStructureCohomology (v (e j) ≫ q F y) 1) = 0 := by
    unfold v
    rw [Category.assoc]
    exact hg
  have hZ : z.val ∈ Set.range (actualNormalizationComponentι (q F y) e j ≫
      (actualGenericStalkCoproductMap (X F y)).fromNormalization) := by
    rw [hz, exceptional_range]
    exact hm
  obtain ⟨N⟩ := actualForgetOnlyMarkGeometricCanonical_exceptional_hasNode
    F y O A e j hO hAff hRange hZero hb hm z hZ
  let _ : Etale N.toCurve := N.curveEtale
  let _ : Etale N.toNode := N.nodeEtale
  have hn : ¬ SmoothAt (p F y O A) (c F y O A z) := by
    rw [← N.curve_point]
    exact (actualEtaleSplitNodeChart_not_smoothAt_iff (p F y O A) N.toCurve N.toNode
      N.ground_square N.point).mpr N.origin_point
  exact (hn hs).elim

include e in
/-- Smoothness at the marked image forces the original unmarked geometric
fibre to have finite automorphism group. -/
theorem actualForgetOnlyMarkGeometricCanonical_finite_of_smoothImage
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    [LocallyOfFiniteType (p F y O A)] (z : (W F y O A).toScheme) (hz : z.val = xMark F y)
    (hs : SmoothAt (p F y O A) (c F y O A z)) :
    Finite (MarkedFamilyIso (q F y) (q F y) (noMarks (X F y)) (noMarks (X F y))) := by
  let Q := F.prestable.geometricFibres K y
  exact finite_actualNumericallyStableNodalMarkedAutomorphisms (q F y) e (noMarks (X F y))
    (fun i => Fin.elim0 i) Q.nodal Q.dimension.le (fun k =>
      actualForgetOnlyMarkGeometricCanonical_positive_of_smoothImage
        F y O A e k hO hAff hRange z hz hs)

end WP.AlgebraicGeometry.MarkedCurves
