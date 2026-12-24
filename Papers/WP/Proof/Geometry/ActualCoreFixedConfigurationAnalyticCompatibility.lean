import Papers.WP.Proof.Geometry.ActualCoreAmbientAnalyticInclusion
import Papers.WP.Proof.Geometry.ActualSurfaceFiniteCWType

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology Manifold ContDiff
open Set Metric Topology Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- The true boundary is contained in the full CW frontier image.
The full image also contains geodesic seams, so no equality is asserted. -/
theorem actualCore_frontier_subset_CWBoundaryImage
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (δ : ℝ) :
    (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) ⁻¹'
      frontier (deepParabolicTruncation Γ δ) ⊆ actualCoreBoundaryImage Γ o δ := by
  intro p hp
  by_contra hn
  have hr : p ∈ range (actualLiftInteriorProjection Γ o (deepParabolicTruncation Γ δ)) := by
    rw [actualCoreInterior_range_eq_compl]
    exact hn
  obtain ⟨z, hz⟩ := hr
  let f : interior (actualTruncatedCell Γ o δ) → OrbitSurface Γ :=
    fun z => OrbitSurface.projection Γ z
  have ho : IsOpen (range f) :=
    (isOpenEmbedding_projection_interior Γ o (actualTruncatedCell Γ o δ)
      inter_subset_left).isOpen_range
  have hs : range f ⊆ deepParabolicTruncation Γ δ := by
    rintro _ ⟨z, rfl⟩
    exact (interior_subset z.property).2
  have hi : p.val ∈ interior (deepParabolicTruncation Γ δ) := by
    apply interior_maximal hs ho
    exact ⟨z, congrArg Subtype.val hz⟩
  exact hp.2 hi

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})


/-- All analytic and actual cusp data are supplied at this fixed configuration.
No normal producer is called and no second depth or finite atlas is selected. -/
theorem actualCoreFixedConfiguration_analyticCompatibility :
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ)).Finite ∧
    IsManifold (𝓡∂ 2) ω (deepParabolicTruncation Γ δ) ∧
    IsManifold (𝓡∂ 2) 1 (deepParabolicTruncation Γ δ) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ω
      (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) ∧
    (∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
      ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        let T := e.symm.trans f
        let S := (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)
        ContDiffOn ℝ ω ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ∧
          ∀ z ∈ S, 0 < (fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S z).det) ∧
    IsCompact (deepParabolicTruncation Γ δ) ∧
    ConnectedSpace (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).interior (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) ⊆ actualCoreBoundaryImage Γ o δ ∧
    Nonempty ((𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) ≃ₜ
      frontier (deepParabolicTruncation Γ δ)) ∧
    Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (deepParabolicTruncation Γ δ)) ≃
      ParabolicCuspClass Γ) ∧
    Finite (ParabolicCuspClass Γ) ∧
    Nonempty (ActualIdealNuQuotient Γ hf o F hD ≃ ParabolicCuspClass Γ) ∧
    ((⋃ c : ParabolicCuspClass Γ,
      range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c)) = (deepParabolicTruncation Γ δ)ᶜ) ∧
    Pairwise (fun c d : ParabolicCuspClass Γ => Disjoint
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c))
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut d))) ∧
    (∀ c : ParabolicCuspClass Γ,
      let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c
      IsOpenEmbedding (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c) ∧
      range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c) = cuspClassRegionAt Γ δ c ∧
      IsOpenEmbedding (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i)
        (hform i) (hq i) δ hδ hsmall) ∧
      (∀ x : AddCircle (q i),
        (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i)
          δ hδ hsmall
          (x, ⟨0, le_rfl, actualInwardCuspWidth_pos (q i) (hq i) δ hδ hsmall⟩)).val =
            actualHorocycle Γ (γ i) (P i) (q i) (hform i) δ x)) := by
  let := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  refine ⟨actualFiniteReorientedAtlas_finite Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedCoreIsManifoldAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedCoreIsManifoldOne Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedCoreInclusion_realAnalytic Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedAtlas_analyticOn_positiveWithin Γ hf o F hD γ P q hprim hq hform
      hpole δ hδ hsmall hcut,
    isCompact_deepParabolicTruncation Γ hf δ hδ,
    actualCoreConnectedSpace Γ hf δ hδ hsmall,
    actualFiniteReorientedAtlas_boundary Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualFiniteReorientedAtlas_interior Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut, ?_,
    ⟨actualFiniteReorientedBoundaryHomeomorph Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut⟩,
    ⟨actualFiniteReorientedBoundaryComponentsEquiv Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut⟩,
    finite_parabolicCuspClass Γ hf,
    ⟨actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut⟩,
    actualJointCuspCylinders_cover Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut,
    actualJointCuspCylinders_pairwise Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut, ?_⟩
  · rw [actualFiniteReorientedAtlas_boundary Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut]
    exact actualCore_frontier_subset_CWBoundaryImage Γ o δ
  · intro c
    exact ⟨actualJointCuspCylinder_isOpenEmbedding Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c,
      range_actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c,
      actualCoreInwardCuspCollar_isOpenEmbedding Γ _ (hprim _) _ _ (hform _) (hq _)
        δ hδ hsmall,
      actualCoreInwardCuspCollar_zero Γ _ (hprim _) _ _ (hform _) (hq _)
        δ hδ hsmall⟩

end WP.Geometry.HyperbolicDirichlet
