import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalComparisonOutside
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! The original geometric comparison transfers nodality to the retained locus
of the literal canonical Proj. -/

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
private abbrev X := F.prestable.curve
private abbrev C := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev p := pullback.fst F.prestable.projection y
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {m n : ℕ} (O : Fin m → (X F).Opens)
  (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))
  (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (k : Fin (n + 1))

private abbrev V (i : Fin m) := p F y ⁻¹ᵁ O i
private abbrev w := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (p F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (w F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (w F y O A)
private abbrev b :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))
private abbrev bad [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] :=
  Set.range (actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5100000 in
-- The comparison identifies actual source and target charts over the same coefficient field.
/-- The image of every original point outside the exceptional component is a smooth point
or a node of the actual geometric section Proj. -/
theorem actualForgetOnlyMarkGeometricCanonical_nodalAt_offBadComponent
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hMark : (J F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e k).val)
    (hUnit : ∀ i j, IsUnit (w F y O A i j)) (x : (W F y O A).toScheme)
    (hOff :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      x.val ∉ bad F y e k) :
    let c := actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit
    SmoothAt (b F y O A) (c x) ∨ Nonempty (NodeNeighbourhood (b F y O A) (c x)) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let Q := F.prestable.geometricFibres K y
  let _ : IsProper (q F y) := Q.proper
  obtain ⟨T, U, a, E, _, hx, _, ha, hE, _⟩ :=
    actualForgetOnlyMarkGeometricCanonicalComparison_openChart_offBadComponent
      F y O A e k hO hAff hRange hMark x.val hOff
  let c := actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit
  let tx : T.toScheme := ⟨x.val, hx⟩
  have htx : a tx = x := by
    apply Subtype.ext
    exact congrArg (fun f : T.toScheme ⟶ C F y => f tx) ha
  let j := E.hom ≫ U.ι
  let I := actualAffineSectionRing_groundProjIso (q F y) (V F y O) (w F y O A)
  have hI : I.inv ≫ gradedProjToCoefficients (actualAffineSectionRing_grade (q F y)
        (V F y O) (w F y O A)) = b F y O A := by
    have h := actualAffineSectionRing_groundProjIso_toBase (q F y) (V F y O) (w F y O A)
    change I.hom ≫ b F y O A = _ at h
    rw [← h, Iso.inv_hom_id_assoc]
  have hc : c ≫ b F y O A = (W F y O A).ι ≫ q F y := by
    rw [← hI, ← Category.assoc]
    exact actualAffineSectionProj_generatedMap_over (V F y O) (w F y O A) (q F y) hUnit
  have hj : j ≫ b F y O A = T.ι ≫ q F y := by
    change (E.hom ≫ U.ι) ≫ b F y O A = _
    rw [show E.hom ≫ U.ι = a ≫ c from hE, Category.assoc, hc, ← Category.assoc, ha]
  have ptx : j tx = c x := by
    change (E.hom ≫ U.ι) tx = c x
    rw [show E.hom ≫ U.ι = a ≫ c from hE, Scheme.Hom.comp_apply, htx]
  have hTag := atWorstNodal_openImmersion (q F y) T.ι Q.nodal tx
  change SmoothAt (b F y O A) (c x) ∨ Nonempty (NodeNeighbourhood (b F y O A) (c x))
  rw [← ptx]
  rw [← hj] at hTag
  rcases hTag with hs | hn
  · obtain ⟨Y, f, hf, z, hz, hSmooth⟩ := hs
    let _ : IsOpenImmersion f := hf
    refine Or.inl ⟨Y, f ≫ j, inferInstance, z, ?_, ?_⟩
    · change j (f z) = j tx
      rw [hz]
    · rw [Category.assoc]
      exact hSmooth
  · obtain ⟨N⟩ := hn
    let _ : Etale N.toCurve := N.curveEtale
    exact Or.inr ⟨{
      U := N.U
      toCurve := N.toCurve ≫ j
      toNode := N.toNode
      curveEtale := inferInstance
      nodeEtale := N.nodeEtale
      point := N.point
      curve_point := by rw [Scheme.Hom.comp_apply, N.curve_point]
      origin_point := N.origin_point
      ground_square := (Category.assoc N.toCurve j (b F y O A)).trans N.ground_square }⟩

end WP.AlgebraicGeometry.MarkedCurves
