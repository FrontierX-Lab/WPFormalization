import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkOriginalGoodFibreComponentCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalLinePowerAffineOutsideComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The original geometric canonical comparison is locally an isomorphism away from the
exceptional component. The source opens are prescribed nonvanishing opens of actual powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.AlgebraicGeometry WP.Geometry.Prestable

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

private abbrev droppedComponent
    [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] :=
  Set.range (actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 7600000 in
-- Use actual normalized positive powers and interpolate at the conductor.
/-- Every point outside the marked exceptional component has an original affine
nonvanishing neighbourhood exactly over its literal standard Proj open. -/
theorem actualForgetOnlyMarkGeometricCanonicalComparison_openChart_offBadComponent
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hMark : (J F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e k).val)
    (x : C F y)
    (hOff :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      x ∉ droppedComponent F y e k) :
    letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
    ∃ (T : (C F y).Opens) (U : (Proj (G F y O A)).Opens)
      (a : T.toScheme ⟶ (W F y O A).toScheme) (E : T.toScheme ≅ U.toScheme)
      (hUnit : ∀ i j, IsUnit (w F y O A i j)),
      x ∈ T ∧ Disjoint (droppedComponent F y e k) (T : Set (C F y)) ∧
        a ≫ (W F y O A).ι = T.ι ∧
        let c := actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit
        E.hom ≫ U.ι = a ≫ c ∧ ((c ⁻¹ᵁ U) : Set (W F y O A).toScheme) = Set.range a := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let Q := F.prestable.geometricFibres K y
  let _ : IsProper (q F y) := Q.proper
  let _ : JacobsonSpace ↥(C F y) := LocallyOfFiniteType.jacobsonSpace (q F y)
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (p F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  have hV : iSup (V F y O) = ⊤ := (p F y).iSup_preimage_eq_top hO
  have hF (i : Fin m) : IsAffineOpen (V F y O i) := (hAff i).preimage (p F y)
  have hTop (i : Fin m) : IsAffineOpen (⊤ ⊓ V F y O i) := by simpa only [top_inf_eq] using hF i
  have hOverlap (i j : Fin m) : IsAffineOpen (⊤ ⊓ (V F y O i ⊓ V F y O j)) := by
    let _ : IsSeparated (terminal.from (C F y)) := by
      rw [← terminal.comp_from (q F y)]
      infer_instance
    let _ : IsClosedImmersion (pullback.diagonal (terminal.from (C F y))) := inferInstance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (C F y))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (C F y) hDiagonal _ _ (hF i) (hF j)
  let D := (Scheme.Modules.pullback (p F y)).obj (L F)
  let B := actualRankOneFrame_pullback O A (p F y) (Iso.refl D) hO
  have hw : (fun i j => (actualOpenFrameTransition (V F y O) B i j).val) = w F y O A :=
    actualRankOneFrame_pullback_transition O A (p F y) (Iso.refl D) hO
  have hUnit (i j : Fin m) : IsUnit (w F y O A i j) := by
    rw [← hw]
    exact (actualOpenFrameTransition (V F y O) B i j).isUnit
  obtain ⟨hLift, hSmooth⟩ :=
    actualStableFieldMark_lift_on_normalizedComponent (J F y) 0 (e k) hMark
  have hGood := actualForgetOnlyMarkGeometricCanonical_goodComponent_hasAffinePositiveCover
    F y O A e k hO (by omega) hLift hSmooth
  let ν := (actualGenericStalkCoproductMap (C F y)).fromNormalization
  let _ : IsFinite ν := actualGenericStalkNormalization_isFinite (q F y) e
  have hClosed : IsClosed (droppedComponent F y e k) := by
    change IsClosed (Set.range (ν ∘ actualNormalizationComponentι (q F y) e k))
    rw [Set.range_comp]
    exact ν.isClosedMap _ (actualNormalizationComponentι_isClosed_range (q F y) e k)
  let Z := closure ({x} : Set (C F y)) ∩ (droppedComponent F y e k)ᶜ
  have hZ : Z.Nonempty := ⟨x, subset_closure (by simp), hOff⟩
  obtain ⟨z, ⟨hz, hzOff⟩, hzClosed⟩ := nonempty_inter_closedPoints hZ
    (isClosed_closure.isLocallyClosed.inter hClosed.isOpen_compl.isLocallyClosed)
  have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hz
  obtain ⟨d, hd, s, hAt, hAffine, hDisjoint⟩ :=
    actualNodalLinePower_exists_affineNonvanishing_awayFromComponent (q F y) Q.nodal Q.dimension.le
      e k (V F y O) (w F y O A) hV hTop hOverlap hUnit hGood z hzClosed hzOff
  let T := actualZariskiLinePowerSections_nonvanishing (V F y O) (w F y O A) s
  let U := Proj.basicOpen (G F y O A)
    (actualZariskiLineSectionRing_gradeInclusion (V F y O) (w F y O A) d s)
  have hT : T ≤ W F y O A := by
    exact iSup_le fun i => le_iSup (fun j :
      (Σ a : ℕ, {t : actualZariskiLinePowerSections (V F y O) (w F y O A) a // 0 < a}) ×
        Fin m => actualZariskiLinePowerSections_chartOpen (V F y O) (w F y O A) j.1.2.val j.2)
      (⟨⟨d, ⟨s, hd⟩⟩, i⟩)
  let a := (C F y).homOfLE hT
  obtain ⟨E, hE⟩ := actualZariskiLineSectionProj_generatedMap_isoOn_affineNonvanishing
    (V F y O) (w F y O A) hUnit hTop hOverlap hd s hAffine
  refine ⟨T, U, a, E, hUnit, hxz.mem_open T.isOpen hAt, hDisjoint,
    (C F y).homOfLE_ι hT, hE, ?_⟩
  let c := actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit
  let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion ((C F y).homOfLE hT))
  change ((c ⁻¹ᵁ U) : Set (W F y O A).toScheme) = (a.opensRange : Set (W F y O A).toScheme)
  have hPre : c ⁻¹ᵁ U = a.opensRange := by
    change c ⁻¹ᵁ U = ((C F y).homOfLE hT).opensRange
    rw [Scheme.opensRange_homOfLE]
    exact actualZariskiLineSectionProj_generatedMap_preimage (V F y O) (w F y O A) s hd hUnit
  exact congrArg (fun V : (W F y O A).toScheme.Opens => (V : Set (W F y O A).toScheme)) hPre

set_option maxRecDepth 4200 in
set_option maxHeartbeats 5200000 in
-- Compare the same two original points in the pullback of the prescribed standard open.
/-- Every fibre of the actual canonical comparison meeting the complement of the
exceptional component consists of a single original point. -/
theorem actualForgetOnlyMarkGeometricCanonicalComparison_singletonFibre_offBadComponent
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hMark : (J F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e k).val)
    (hUnit : ∀ i j, IsUnit (w F y O A i j))
    (x z : (W F y O A).toScheme)
    (hOff :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      x.val ∉ droppedComponent F y e k)
    (hEq : actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit x =
      actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit z) : x = z := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
  obtain ⟨T, U, a, E, _, hx, _, ha, he, hPre⟩ :=
    actualForgetOnlyMarkGeometricCanonicalComparison_openChart_offBadComponent
      F y O A e k hO hAff hRange hMark x.val hOff
  let c := actualZariskiLineSectionProj_generatedMap (V F y O) (w F y O A) hUnit
  let tx : T.toScheme := ⟨x.val, hx⟩
  have htx : a tx = x := by
    apply Subtype.ext
    exact congrArg (fun b : T.toScheme ⟶ C F y => b tx) ha
  have hcx : c x ∈ U := by
    have hx' : (E.hom tx).val = c (a tx) :=
      congrArg (fun b : T.toScheme ⟶ Proj (G F y O A) => b tx) he
    rw [← htx, ← hx']
    exact (E.hom tx).property
  change c x = c z at hEq
  have hcz : z ∈ c ⁻¹ᵁ U := by
    change c z ∈ U
    rwa [← hEq]
  change z ∈ ((c ⁻¹ᵁ U) : Set (W F y O A).toScheme) at hcz
  rw [show ((c ⁻¹ᵁ U) : Set (W F y O A).toScheme) = Set.range a from hPre] at hcz
  obtain ⟨tz, htz⟩ : ∃ t : T.toScheme, a t = z := hcz
  have hs : (a ≫ c) tx = (a ≫ c) tz := by
    change c (a tx) = c (a tz)
    rwa [htx, htz]
  rw [show a ≫ c = E.hom ≫ U.ι from he.symm] at hs
  have ht : tx = tz :=
    (U.ι.isOpenEmbedding.injective.comp E.hom.homeomorph.injective) hs
  rw [← htx, ← htz, ht]

end WP.AlgebraicGeometry.MarkedCurves
