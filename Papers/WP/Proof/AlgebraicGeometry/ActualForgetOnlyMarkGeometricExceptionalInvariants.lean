import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricExceptionalNode
import Papers.WP.Proof.AlgebraicGeometry.ActualExceptionalProjectionOpenIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkContractionGenusStability

/-! The original exceptional geometric fibre preserves genus and has positive
unmarked normalized degree on each retained component. -/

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

set_option maxRecDepth 5200 in
set_option maxHeartbeats 6800000 in
-- Use the same original comparison for the new node and for every retained normalization.
/-- The absolute canonical Proj of an original geometric fibre with the exceptional marked
bridge is nodal, preserves the native genus and has positive normalized degrees. -/
theorem actualForgetOnlyMarkGeometricExceptional_invariants
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hZero : Module.finrank K (nativeStructureCohomology (v (e j) ≫ q F y) 1) = 0)
    (hBranches : Nat.card (originalNormalizedSpecialPoints (q F y) e (noMarks (X F y)) j) = 2)
    (hMark : xMark F y ∈ (e j).val)
    (hW : W F y O A = ⊤) (b : X F y ⟶ Y F y O A) [Surjective b]
    (hb : (W F y O A).ι ≫ b = c F y O A) (hbOver : b ≫ p F y O A = q F y)
    [IsProper (p F y O A)] [IsNoetherian (Y F y O A)] [IsReduced (Y F y O A)]
    [ConnectedSpace ↥(Y F y O A)]
    (hDim : topologicalKrullDim (Y F y O A) ≤ 1) :
    AtWorstNodal (p F y O A) ∧ Module.finrank K (nativeStructureCohomology (p F y O A) 1) = g ∧
      ∃ l : ℕ, ∃ e' : Fin (l + 1) ≃ IrreducibleComponent (Y F y O A),
        ActualUnmarkedNormalizedStabilityComparison (q F y) (p F y O A) e e' := by
  cases n with
  | zero =>
    obtain ⟨k, hne, _⟩ := actualForgetOnlyMarkBadFibre_exists_externalNode
      F y e j hRange hZero hBranches
    exact (hne (Fin.ext (by omega))).elim
  | succ n =>
    let Q := F.prestable.geometricFibres K y
    let _ : ConnectedSpace ↥(X F y) :=
      actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
    let _ : Finite (MarkedFamilyIso (q F y) (q F y) (σ F y) (σ F y)) := F.stable K y
    obtain ⟨D⟩ := actualForgetOnlyMarkGeometricCanonical_exceptionalChart
      F y O A e j hO hAff hRange hZero hBranches hMark
    let z : (W F y O A).toScheme := ⟨xMark F y, by rw [hW]; trivial⟩
    have hz : z.val ∈ Set.range (actualNormalizationComponentι (q F y) e j ≫
        (actualGenericStalkCoproductMap (X F y)).fromNormalization) :=
      (exceptional_range F y e j).symm ▸ hMark
    have hAt : b (xMark F y) = c F y O A z :=
      congrArg (fun f : (W F y O A).toScheme ⟶ Y F y O A => f z) hb
    have hNode : Nonempty (NodeNeighbourhood (p F y O A) (b (xMark F y))) := by
      rw [hAt]
      exact actualForgetOnlyMarkGeometricCanonical_exceptional_hasNode
        F y O A e j hO hAff hRange hZero hBranches hMark z hz
    let _ : IsProper (b ≫ p F y O A) := by rw [hbOver]; infer_instance
    let _ : IsProper b := IsProper.of_comp b (p F y O A)
    obtain ⟨hFibre, hOpen⟩ := actualExceptionalProjection_fibre_and_open F y O A e j D
      hO hAff hRange hMark hW b hb
    obtain ⟨hClosed, hIso⟩ := actualExceptionalProjection_complement_isIso F y O A e j D
      hO hAff hRange hMark hW b hb
    have hZero' : Module.finrank K
        (nativeStructureCohomology (actualNormalizedComponentGround (q F y) e j) 1) = 0 := by
      have ha : v (e j) ≫ q F y = actualNormalizedComponentGround (q F y) e j :=
        Category.assoc _ _ _
      rw [← ha]
      exact hZero
    have hBad : ¬ 2 < 2 * Module.finrank K
        (nativeStructureCohomology (actualNormalizedComponentGround (q F y) e j) 1) +
          Nat.card (originalNormalizedSpecialPoints (q F y) e (noMarks (X F y)) j) := by
      rw [hZero', hBranches]
      decide
    have hSmooth := (actualStableFieldMark_lift_on_normalizedComponent (J F y) 0 (e j) hMark).2
    obtain ⟨hNodal, hRank, hComparison⟩ := actualOneMarkContraction_genus_and_stability_of_open
      (q F y) (p F y O A) e j (σ F y) (J F y).prestable.section_eq Q.nodal Q.dimension.le
      hDim hSmooth hRange Q.genus hBad b hbOver (b (xMark F y)) hNode hFibre hOpen hClosed hIso
    exact ⟨hNodal, hRank, n, hComparison⟩

end WP.AlgebraicGeometry.MarkedCurves
