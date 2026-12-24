import Papers.WP.Proof.Geometry.ActualDirichletOpenCells
import Papers.WP.Proof.Geometry.ActualCoreAtDepth

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (δ : ℝ)

/-- The image of the ENTIRE actual lifted-cell frontier in the same original core.
This includes geodesic seams, as well as cusp boundary arcs. -/
def actualCoreBoundaryImage : Set (deepParabolicTruncation Γ δ) :=
  (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) ⁻¹'
    (OrbitSurface.projection Γ '' frontier (actualTruncatedCell Γ o δ))

theorem isClosed_actualTruncatedCell : IsClosed (actualTruncatedCell Γ o δ) :=
  isClosed_dirichletLift Γ o _
    (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Γ δ).isClosed_compl

/-- Compactness concerns the actual full frontier, not an assumed boundary model. -/
theorem isCompact_actualTruncatedFrontier (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hδ : 0 < δ) : IsCompact (frontier (actualTruncatedCell Γ o δ)) :=
  (isCompact_actualTruncatedCell Γ hf o δ hδ).of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr (isClosed_actualTruncatedCell Γ o δ))

theorem isClosed_actualCoreBoundaryImage (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hδ : 0 < δ) : IsClosed (actualCoreBoundaryImage Γ o δ) :=
  ((isCompact_actualTruncatedFrontier Γ o δ hf hδ).image
    (OrbitSurface.continuous_projection Γ)).isClosed.preimage continuous_subtype_val

theorem isCompact_actualCoreBoundaryImage (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hδ : 0 < δ) : IsCompact (actualCoreBoundaryImage Γ o δ) := by
  let : CompactSpace (deepParabolicTruncation Γ δ) :=
    isCompact_iff_compactSpace.mp (isCompact_deepParabolicTruncation Γ hf δ hδ)
  exact (isClosed_actualCoreBoundaryImage Γ o δ hf hδ).isCompact

/-- Surjectivity and full frontier-fiber isolation identify the true open 2-cell image. -/
theorem actualCoreInterior_range_eq_compl :
    range (actualLiftInteriorProjection Γ o (deepParabolicTruncation Γ δ)) =
      (actualCoreBoundaryImage Γ o δ)ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩ ⟨w, hw, hp⟩
    exact disjoint_left.mp (actualDeepCore_frontier_fibers_disjoint Γ o δ)
      ⟨z, z.property, rfl⟩ ⟨w, hw, hp⟩
  · intro hp
    obtain ⟨z, hz⟩ := surjective_actualDirichletLiftProjection Γ o
      (deepParabolicTruncation Γ δ) p
    have hi : (z : ℍ) ∈ interior (actualTruncatedCell Γ o δ) := by
      by_contra hn
      apply hp
      refine ⟨z, ?_, congrArg Subtype.val hz⟩
      rw [(isClosed_actualTruncatedCell Γ o δ).frontier_eq]
      exact ⟨z.property, hn⟩
    exact ⟨⟨z, hi⟩, hz⟩

/-- An actual homeomorphism onto the complement of the actual full boundary image. -/
def actualCoreInteriorComplementHomeomorph :
    interior (actualTruncatedCell Γ o δ) ≃ₜ
      {p : deepParabolicTruncation Γ δ // p ∉ actualCoreBoundaryImage Γ o δ} :=
  (actualLiftInteriorHomeomorph Γ o (deepParabolicTruncation Γ δ)).trans
    (Homeomorph.setCongr (actualCoreInterior_range_eq_compl Γ o δ))

@[simp] theorem actualCoreInteriorComplementHomeomorph_apply
    (z : interior (actualTruncatedCell Γ o δ)) :
    ((actualCoreInteriorComplementHomeomorph Γ o δ z :
      deepParabolicTruncation Γ δ) : OrbitSurface Γ) = OrbitSurface.projection Γ z := rfl

end WP.Geometry.HyperbolicDirichlet
