import Papers.WP.Proof.AlgebraicGeometry.ActualStableFlatAffineCoefficientCharts

/-! Affine charts at a finite stage for a prestable curve with no stability assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open WP.AlgebraicGeometry.UniversalSmoothing NodeSectionExpansion
open ActualFiniteCoefficientStage TensorProduct

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

theorem actualPrestableMarkedCurvePoint_finiteCoefficientNodalChart
    [DecidableEq R] {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (x : F.curve) :
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.curve) (z : Z),
      j z = x ∧ IsOpenImmersion j ∧
        SmoothOfRelativeDimension 1 (j ≫ F.projection)) ∨
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.curve) (z : Z),
      j z = x ∧ Etale j ∧
      ∃ c : ActualRelativeStandardNodeChart F.projection j,
        Nonempty (ActualFiniteCoefficientNodalAffineNeighbourhood K R c z)) := by
  let _ : IsProper F.projection := F.proper
  let _ : Flat F.projection := F.flat
  let _ : LocallyOfFinitePresentation F.projection := F.lfp
  obtain ⟨Z, j, z, hx, hEt, hChart⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase F.projection
      (fun L _ b ↦ (F.geometricFibres L b).nodal) x
  rcases hChart with ⟨hOpen, hDim⟩ | hNode
  · exact Or.inl ⟨Z, j, z, hx, hOpen, hDim⟩
  · obtain ⟨c⟩ := hNode
    exact Or.inr ⟨Z, j, z, hx, hEt, c,
      exists_actualFiniteCoefficientNodalAffineNeighbourhood K R c z⟩

theorem actualPrestableMarkedCurvePoint_finiteCoefficientAffineChart
    [DecidableEq R] {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (x : F.curve) :
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.curve) (z : Z),
      j z = x ∧ IsOpenImmersion j ∧
        Nonempty (ActualSmoothAffineCoefficientNeighbourhood K R
          (j ≫ F.projection) z)) ∨
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.curve) (z : Z),
      j z = x ∧ Etale j ∧
      ∃ c : ActualRelativeStandardNodeChart F.projection j,
        Nonempty (ActualFiniteCoefficientNodalAffineNeighbourhood K R c z)) := by
  rcases actualPrestableMarkedCurvePoint_finiteCoefficientNodalChart K R F x with hSmooth | hNodal
  · obtain ⟨Z, j, z, hz, hOpen, hDim⟩ := hSmooth
    let _ : SmoothOfRelativeDimension 1 (j ≫ F.projection) := hDim
    exact Or.inl ⟨Z, j, z, hz, hOpen,
      exists_actualSmoothAffineCoefficientNeighbourhood K R (j ≫ F.projection) z⟩
  · exact Or.inr hNodal

private theorem specChartScalarComparison (w : Finset R) (A : CommRingCat.{0})
    (q : Spec A ⟶ Spec (CommRingCat.of R)) (B : Type) [CommRing B]
    [Algebra (affineFiniteCoefficientAlgebra K R w) B]
    (e : let _ : Algebra R A := (Spec.preimage q).hom.toAlgebra
      R ⊗[affineFiniteCoefficientAlgebra K R w] B ≃ₐ[R] A) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap (affineFiniteCoefficientAlgebra K R w) B))
    ∃ f : Spec A ≅ pullback (baseMap K R w) p, f.hom ≫ pullback.fst _ _ = q := by
  intro p
  let _ : Algebra R A := (Spec.preimage q).hom.toAlgebra
  let μ := pullbackSpecIso (affineFiniteCoefficientAlgebra K R w) R B
  let f := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫ μ.symm
  refine ⟨f, ?_⟩
  change (Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ μ.inv) ≫ pullback.fst _ _ = q
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  have hMap : CommRingCat.ofHom (algebraMap R (R ⊗[affineFiniteCoefficientAlgebra K R w] B)) ≫
      e.toRingEquiv.toCommRingCatIso.hom = Spec.preimage q :=
    CommRingCat.hom_ext (RingHom.ext e.commutes)
  rw [hMap, Spec.map_preimage]

variable {g n : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)

set_option maxHeartbeats 1300000 in
-- Retain the comparison with the original étale map in each of the two charts.
theorem exists_actualPrestableFlatNodalAffineCoefficientChart (x : F.curve) :
    Nonempty {C : ActualFlatAffineCoefficientChart K R F.projection x //
      HasActualNodalFieldFibres C.projection} := by
  classical
  rcases actualPrestableMarkedCurvePoint_finiteCoefficientAffineChart K R F x with hSmooth | hNode
  · obtain ⟨Z, j, z, hz, hOpen, ⟨N⟩⟩ := hSmooth
    let _ : IsOpenImmersion j := hOpen
    let _ : IsOpenImmersion N.intoOriginal := N.open_intoOriginal
    let _ : CommRing N.coefficients := N.coeffRing
    let _ : Algebra (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients := N.coeffAlgebra
    let _ : Algebra.IsStandardSmoothOfRelativeDimension 1
      (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients := N.standardSmooth
    let _ : Algebra.IsStandardSmooth (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
    let q := N.intoOriginal ≫ (j ≫ F.projection)
    let r := Spec.map (CommRingCat.ofHom
      (algebraMap (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients))
    let _ : Smooth r := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr
        (inferInstance : Algebra.Smooth (affineFiniteCoefficientAlgebra K R N.stage)
          N.coefficients))
    have hDim : SmoothOfRelativeDimension 1 r := (HasRingHomProperty.Spec_iff
      (P := @SmoothOfRelativeDimension 1)).mpr
        (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) _
          ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr N.standardSmooth))
    have hNodal : HasActualNodalFieldFibres r := by
      intro L _ y
      let _ : SmoothOfRelativeDimension 1 (pullback.snd r y) :=
        MorphismProperty.pullback_snd _ _ hDim
      exact atWorstNodal_of_smooth _
    obtain ⟨E, hE⟩ := specChartScalarComparison K R N.stage N.ring q N.coefficients N.scalarIso
    refine ⟨⟨{
      ring := N.ring
      intoOriginal := N.intoOriginal ≫ j
      etale := inferInstance
      point := N.point
      point_eq := (congrArg j N.point_eq).trans hz
      stage := N.stage
      model := _
      projection := r
      affine := inferInstance
      flat := inferInstance
      finitePresentation := inferInstance
      original := E
      original_over := ?_ }, hNodal⟩⟩
    rw [Category.assoc]
    exact hE
  · obtain ⟨Z, j, z, hz, hEt, c, ⟨N⟩⟩ := hNode
    let _ : Etale j := hEt
    let _ : IsOpenImmersion N.toNeighbourhood := N.open_toNeighbourhood
    let _ : CommRing c.coeff := c.coeffRing
    let _ : Algebra R c.coeff := (Spec.preimage c.v).hom.toAlgebra
    let _ : Algebra (NodeTensor.CoordinateRing c.coeff c.smoothing) N.ring :=
      (Spec.preimage (N.toNeighbourhood ≫ c.n)).hom.toAlgebra
    obtain ⟨w, Y, p, E, hAff, hFlat, hFP, hNodal, hRead⟩ :=
      exists_actualNodalFlatRelativeAffineCoefficientSchemeModel K R c.coeff c.smoothing
        N.ring N.coefficientModel
    refine ⟨⟨{
      ring := N.ring
      intoOriginal := N.toNeighbourhood ≫ j
      etale := inferInstance
      point := N.point
      point_eq := (congrArg j N.point_eq).trans hz
      stage := w
      model := Y
      projection := p
      affine := hAff
      flat := hFlat
      finitePresentation := hFP
      original := E
      original_over := ?_ }, hNodal⟩⟩
    rw [hRead]
    change Spec.map ((Spec.preimage c.v) ≫ CommRingCat.ofHom
      (algebraMap c.coeff (NodeTensor.CoordinateRing c.coeff c.smoothing)) ≫
        Spec.preimage (N.toNeighbourhood ≫ c.n)) = _
    simpa only [Spec.map_comp, Spec.map_preimage, Category.assoc, relativeAffineNodeProjection,
      NodeTensor.coefficientHom_eq_algebraMap]
      using N.projection_eq.symm

theorem exists_actualPrestableFlatNodalAffineCoefficientCover :
    ∃ (s : Finset ↥F.curve)
      (c : ∀ x : s, {C : ActualFlatAffineCoefficientChart K R F.projection x.1 //
        HasActualNodalFieldFibres C.projection}),
      ∀ z : F.curve, ∃ x : s, z ∈ Set.range (c x).1.intoOriginal := by
  classical
  let p := F.projection
  let _ : IsProper p := F.proper
  let _ : CompactSpace ↥F.curve := QuasiCompact.compactSpace_of_compactSpace p
  let c (x : F.curve) := (exists_actualPrestableFlatNodalAffineCoefficientChart K R F x).some
  let U (x : F.curve) := Set.range (c x).1.intoOriginal
  have hOpen (x : F.curve) : IsOpen (U x) := by
    let _ : Etale (c x).1.intoOriginal := (c x).1.etale
    exact (c x).1.intoOriginal.isOpenMap.isOpen_range
  have hCover : (Set.univ : Set F.curve) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (c x).1.point, (c x).1.point_eq⟩
  have hCompact : IsCompact (Set.univ : Set F.curve) := isCompact_univ
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover U hOpen hCover
  refine ⟨s, fun x ↦ c x.1, fun z ↦ ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨⟨x, hx⟩, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
