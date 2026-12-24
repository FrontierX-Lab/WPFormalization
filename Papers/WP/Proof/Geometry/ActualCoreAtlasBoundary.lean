import Papers.WP.Proof.Geometry.ActualCoreHalfPlaneAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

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


/-- Boundary compatibility is proved for EVERY native chart, before choosing chartAt. -/
theorem actualCoreNativeHalfPlaneChart_zero_iff
    (e : OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2))
    (he : e ∈ actualCoreNativeHalfPlaneAtlas Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut) (p : deepParabolicTruncation Γ δ) (hp : p ∈ e.source) :
    (e p).val 0 = 0 ↔ p.val ∈ frontier (deepParabolicTruncation Γ δ) := by
  rcases he with ⟨r, hr, rfl⟩ | ⟨c, a, rfl⟩
  · have hpos := actualCoreInteriorHalfPlaneChart_normal_pos Γ δ r p hr hp
    have hint := actualCoreInteriorHalfPlaneChart_source_interior Γ δ r p hr hp
    exact iff_of_false (ne_of_gt hpos) (fun hb => hb.2 hint)
  · exact actualCoreCollarHalfPlaneChart_zero_iff Γ hf _ (hprim _) _ _ (hform _) (hq _)
      δ hδ hsmall a p hp

/-- In particular the selected chartAt belongs to this proved boundary-compatible atlas. -/
theorem actualCoreHalfPlaneChartAt_zero_iff (p : deepParabolicTruncation Γ δ) :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (chartAt (EuclideanHalfSpace 2) p p).val 0 = 0 ↔
      p.val ∈ frontier (deepParabolicTruncation Γ δ) := by
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact actualCoreNativeHalfPlaneChart_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut _ (chart_mem_atlas (EuclideanHalfSpace 2) p) p
      (mem_chart_source (EuclideanHalfSpace 2) p)

/-- The native atlas boundary is the original ambient frontier; no generic C⁰
chart-independence or C¹ boundary theorem is invoked. -/
theorem actualCoreHalfPlaneAtlas_boundary :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) := by
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  ext p
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using
      actualCoreHalfPlaneChartAt_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut p

theorem actualCoreHalfPlaneAtlas_interior :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).interior (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) := by
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  rw [← ModelWithCorners.compl_boundary, actualCoreHalfPlaneAtlas_boundary Γ hf o F hD
    γ P q hprim hq hform hpole δ hδ hsmall hcut]
  ext p
  change p.val ∉ frontier (deepParabolicTruncation Γ δ) ↔
    p.val ∈ interior (deepParabolicTruncation Γ δ)
  constructor
  · intro hp
    by_contra hn
    exact hp ⟨subset_closure p.property, hn⟩
  · exact fun hp hb => hb.2 hp

/-- The true manifold-boundary subspace and the original ambient frontier are the
same topological circle family, rather than merely two equally sized label sets. -/
def actualCoreAtlasBoundaryHomeomorph :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) ≃ₜ
      frontier (deepParabolicTruncation Γ δ) := by
  letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  refine (Homeomorph.setCongr (actualCoreHalfPlaneAtlas_boundary Γ hf o F hD γ P q
    hprim hq hform hpole δ hδ hsmall hcut)).trans ?_
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ)).homeomorphOfSubsetRange
      (fun p hp => ⟨⟨p, (isCompact_deepParabolicTruncation Γ hf δ hδ).isClosed.frontier_subset hp⟩,
        rfl⟩)

def actualCoreAtlasBoundaryComponentsEquiv :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    ConnectedComponents ((modelWithCornersEuclideanHalfSpace 2).boundary
      (deepParabolicTruncation Γ δ)) ≃ ParabolicCuspClass Γ := by
  letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  let E := actualCoreAtlasBoundaryHomeomorph Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  have hconn (p : frontier (deepParabolicTruncation Γ δ)) : IsConnected (E ⁻¹' {p}) := by
    have he : E ⁻¹' {p} = {E.symm p} := by
      ext x
      exact E.toEquiv.eq_symm_apply.symm
    rw [he]
    exact isConnected_singleton
  exact (E.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hconn).toEquiv.trans
    (actualCoreBoundaryComponentsEquiv Γ hf δ hδ hsmall)

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicCusps

/-- Connectedness follows from the actual plane projection and actual retraction,
with no finite-type or surface-classification premise. -/
theorem actualCoreConnectedSpace (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) :
    ConnectedSpace (deepParabolicTruncation Γ δ) := by
  let : ConnectedSpace ℍ := horizontalCoordinates.symm.surjective.connectedSpace
    horizontalCoordinates.symm.continuous
  let : ConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).connectedSpace (OrbitSurface.continuous_projection Γ)
  have hs : Function.Surjective (actualCoreRetractionAtDepth Γ hf δ hδ hsmall) :=
    fun p => ⟨p.val, actualCoreRetractionAtDepth_fixed Γ hf δ hδ hsmall p⟩
  exact hs.connectedSpace (actualCoreRetractionAtDepth Γ hf δ hδ hsmall).continuous

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Original group hypotheses and ONE retained-arcs joint construct the actual
half-plane atlas, its genuine frontier and actual boundary components. -/
theorem exists_actual_core_boundary_atlas
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
      (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
      (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
        inFrame (P i) (γ i) = -unipotent (q i))
      (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im}),
      δ < depthBound ∧ δ < 1 / 8 ∧
      letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut
      IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 (deepParabolicTruncation Γ δ) ∧
      IsCompact (deepParabolicTruncation Γ δ) ∧ ConnectedSpace (deepParabolicTruncation Γ δ) ∧
      (∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        ∀ p ∈ e.source, (e p).val 0 = 0 ↔ p.val ∈ frontier (deepParabolicTruncation Γ δ)) ∧
      (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) =
        Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ∧
      (modelWithCornersEuclideanHalfSpace 2).interior (deepParabolicTruncation Γ δ) =
        Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) ∧
      Nonempty (ConnectedComponents ((modelWithCornersEuclideanHalfSpace 2).boundary
        (deepParabolicTruncation Γ δ)) ≃ ParabolicCuspClass Γ) := by
  obtain ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, _⟩ :=
    exists_actual_joint_cusp_collars Γ hf o F hD ho depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut, hδB, hδe, ?_⟩
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall hcut
  exact ⟨actualCoreHalfPlaneIsManifoldZero Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    isCompact_deepParabolicTruncation Γ hf δ hδ, actualCoreConnectedSpace Γ hf δ hδ hsmall,
    actualCoreNativeHalfPlaneChart_zero_iff Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut,
    actualCoreHalfPlaneAtlas_boundary Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut,
    actualCoreHalfPlaneAtlas_interior Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut,
    ⟨actualCoreAtlasBoundaryComponentsEquiv Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut⟩⟩

end WP.Geometry.HyperbolicDirichlet
