import Papers.WP.Proof.AlgebraicGeometry.ActualFlatRelativeNodalCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothChartCoefficientModel

/-! A finite jointly surjective family of affine étale charts on the
original stable curve carries flat affine finite coefficient models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.Prestable
open NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- One actual affine étale chart of a scheme over the original affine
base and its flat finite coefficient scheme model. -/
structure ActualFlatAffineCoefficientChart
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)) (x : X) where
  ring : CommRingCat.{0}
  intoOriginal : Spec ring ⟶ X
  etale : Etale intoOriginal
  point : Spec ring
  point_eq : intoOriginal point = x
  stage : Finset R
  model : Scheme.{0}
  projection : model ⟶ stageSpec K R stage
  affine : IsAffine model
  flat : Flat projection
  finitePresentation : LocallyOfFinitePresentation projection
  original : Spec ring ≅ pullback (baseMap K R stage) projection
  original_over : original.hom ≫ pullback.fst _ _ = intoOriginal ≫ p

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
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

set_option maxHeartbeats 1300000 in
-- The smooth projection and the composed nodal projection both retain their original maps.
/-- Each original stable curve point has an actual affine étale source
chart with an exact flat affine model over a finite coefficient stage. -/
theorem exists_actualStableFlatNodalAffineCoefficientChart (x : F.prestable.curve) :
    Nonempty {C : ActualFlatAffineCoefficientChart K R F.prestable.projection x //
      HasActualNodalFieldFibres C.projection} := by
  classical
  rcases actualStableMarkedCurvePoint_finiteCoefficientAffineChart K R F x with hSmooth | hNode
  · obtain ⟨Z, j, z, hz, hOpen, ⟨N⟩⟩ := hSmooth
    let _ : IsOpenImmersion j := hOpen
    let _ : IsOpenImmersion N.intoOriginal := N.open_intoOriginal
    let _ : CommRing N.coefficients := N.coeffRing
    let _ : Algebra (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients := N.coeffAlgebra
    let _ : Algebra.IsStandardSmoothOfRelativeDimension 1
      (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients := N.standardSmooth
    let _ : Algebra.IsStandardSmooth (affineFiniteCoefficientAlgebra K R N.stage) N.coefficients :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
    let q := N.intoOriginal ≫ (j ≫ F.prestable.projection)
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

/-- Each original stable curve point has an actual affine étale source
chart with an exact flat affine model over a finite coefficient stage. -/
theorem exists_actualStableFlatAffineCoefficientChart (x : F.prestable.curve) :
    Nonempty (ActualFlatAffineCoefficientChart K R F.prestable.projection x) := by
  obtain ⟨⟨C, _⟩⟩ := exists_actualStableFlatNodalAffineCoefficientChart K R F x
  exact ⟨C⟩

/-- One finite cover of the actual stable marked curve by original
étale charts with exact flat affine coefficient models. -/
theorem exists_actualStableFlatNodalAffineCoefficientCover :
    ∃ (s : Finset ↥F.prestable.curve)
      (c : ∀ x : s, {C : ActualFlatAffineCoefficientChart K R F.prestable.projection x.1 //
        HasActualNodalFieldFibres C.projection}),
      ∀ z : F.prestable.curve, ∃ x : s, z ∈ Set.range (c x).1.intoOriginal := by
  classical
  let p := F.prestable.projection
  let _ : IsProper p := F.prestable.proper
  let _ : CompactSpace ↥F.prestable.curve := QuasiCompact.compactSpace_of_compactSpace p
  let c (x : F.prestable.curve) := (exists_actualStableFlatNodalAffineCoefficientChart K R F x).some
  let U (x : F.prestable.curve) := Set.range (c x).1.intoOriginal
  have hOpen (x : F.prestable.curve) : IsOpen (U x) := by
    let _ : Etale (c x).1.intoOriginal := (c x).1.etale
    exact (c x).1.intoOriginal.isOpenMap.isOpen_range
  have hCover : (Set.univ : Set F.prestable.curve) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (c x).1.point, (c x).1.point_eq⟩
  have hCompact : IsCompact (Set.univ : Set F.prestable.curve) := isCompact_univ
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover U hOpen hCover
  refine ⟨s, fun x ↦ c x.1, fun z ↦ ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨⟨x, hx⟩, hz⟩

/-- One finite cover of the actual stable marked curve by original
étale charts with exact flat affine coefficient models. -/
theorem exists_actualStableFlatAffineCoefficientCover :
    ∃ (s : Finset ↥F.prestable.curve)
      (c : ∀ x : s, ActualFlatAffineCoefficientChart K R F.prestable.projection x.1),
      ∀ z : F.prestable.curve, ∃ x : s, z ∈ Set.range (c x).intoOriginal := by
  obtain ⟨s, C, hc⟩ := exists_actualStableFlatNodalAffineCoefficientCover K R F
  exact ⟨s, fun x ↦ (C x).1, hc⟩

end WP.AlgebraicGeometry.MarkedCurves
