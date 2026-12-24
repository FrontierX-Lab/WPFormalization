import Papers.WP.Proof.Geometry.ActualCoreSideQuotient

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (o : ℍ)

/-- An interior representative of the original Dirichlet cell is the only representative
of its actual orbit in the entire closed cell, not just in the interior. -/
theorem interior_dirichlet_projection_fiber (z w : ℍ) (hz : z ∈ interior (dirichletCell Γ o))
    (hw : w ∈ dirichletCell Γ o)
    (hp : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) : z = w := by
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hp
  by_cases h1 : a = 1
  · simpa only [h1, one_smul] using ha
  have hne : o ≠ a⁻¹ • o := by
    intro he
    apply h1
    apply inv_injective
    have h := IsCancelSMul.right_cancel a⁻¹ 1 o (by simpa only [one_smul] using he.symm)
    simpa using h
  have hsub : dirichletCell Γ o ⊆ {v : ℍ | dist v o ≤ dist v (a⁻¹ • o)} :=
    fun _ hv => hv a⁻¹
  have hlt := interior_distance_le_strict o (a⁻¹ • o) z hne (interior_mono hsub hz)
  have hcontact : z ∈ dirichletContact Γ o a⁻¹ := by
    rw [dirichletContact_eq_cell_inter_translate]
    refine ⟨interior_subset hz, mem_smul_set_iff_inv_smul_mem.mpr ?_⟩
    simpa only [inv_inv, ha] using hw
  exact (ne_of_lt hlt hcontact.2).elim

/-- Projection is an open embedding on the interior of every actual subregion L⊆D. -/
theorem isOpenEmbedding_projection_interior (L : Set ℍ) (hL : L ⊆ dirichletCell Γ o) :
    IsOpenEmbedding (fun z : interior L => OrbitSurface.projection Γ z) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
  · intro z w he
    exact Subtype.ext (interior_dirichlet_projection_fiber Γ o z w
      (interior_mono hL z.property) (hL (interior_subset w.property)) he)
  · exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp
      isOpen_interior.isOpenMap_subtype_val

/-- The original projection on the entire original Dirichlet interior. -/
theorem isOpenEmbedding_dirichletInteriorProjection :
    IsOpenEmbedding (fun z : interior (dirichletCell Γ o) => OrbitSurface.projection Γ z) :=
  isOpenEmbedding_projection_interior Γ o _ Subset.rfl

/-- Original interior versus remaining-cell points have disjoint projection images. -/
theorem projection_interior_boundary_disjoint (L : Set ℍ) (hL : L ⊆ dirichletCell Γ o) :
    Disjoint (OrbitSurface.projection Γ '' interior L)
      (OrbitSurface.projection Γ '' (L \ interior L)) := by
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hp⟩
  have he := interior_dirichlet_projection_fiber Γ o z w
    (interior_mono hL hz) (hL hw.1) hp.symm
  exact hw.2 (he ▸ hz)

variable (Y : Set (OrbitSurface Γ))

/-- The genuine original map to Y, restricted to the interior of D∩q⁻¹Y. -/
def actualLiftInteriorProjection (z : interior (dirichletLift Γ o Y)) : Y :=
  ⟨OrbitSurface.projection Γ z, (interior_subset z.property).2⟩

theorem isOpenEmbedding_actualLiftInteriorProjection :
    IsOpenEmbedding (actualLiftInteriorProjection Γ o Y) := by
  have he := isOpenEmbedding_projection_interior Γ o (dirichletLift Γ o Y) inter_subset_left
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact he.continuous.subtype_mk _
  · intro z w hp
    exact he.injective (congrArg Subtype.val hp)
  · exact he.isOpenMap.subtype_mk _

/-- This is a homeomorphism to the actual open image in Y; no disk shape is assumed. -/
def actualLiftInteriorHomeomorph : interior (dirichletLift Γ o Y) ≃ₜ
    Set.range (actualLiftInteriorProjection Γ o Y) :=
  (isOpenEmbedding_actualLiftInteriorProjection Γ o Y).toIsEmbedding.toHomeomorph

omit [IsCancelSMul Γ ℍ] in
/-- The image is the original q-image in the original orbit surface. -/
theorem actualLiftInterior_image :
    (Subtype.val : Y → OrbitSurface Γ) '' Set.range (actualLiftInteriorProjection Γ o Y) =
      OrbitSurface.projection Γ '' interior (dirichletLift Γ o Y) := by
  ext p
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨actualLiftInteriorProjection Γ o Y ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩

/-- The same original deep truncation, with unchanged depth δ and cusp normalization. -/
def actualDeepCoreInteriorHomeomorph (δ : ℝ) :
    interior (dirichletLift Γ o (deepParabolicTruncation Γ δ)) ≃ₜ
      Set.range (actualLiftInteriorProjection Γ o (deepParabolicTruncation Γ δ)) :=
  actualLiftInteriorHomeomorph Γ o (deepParabolicTruncation Γ δ)

theorem actualDeepCore_interior_boundary_fibers_disjoint (δ : ℝ) :
    Disjoint
      (OrbitSurface.projection Γ '' interior (dirichletLift Γ o (deepParabolicTruncation Γ δ)))
      (OrbitSurface.projection Γ ''
        (dirichletLift Γ o (deepParabolicTruncation Γ δ) \
          interior (dirichletLift Γ o (deepParabolicTruncation Γ δ)))) :=
  projection_interior_boundary_disjoint Γ o _ inter_subset_left

/-- For the true closed deep-core lift this is also separation from its full frontier. -/
theorem actualDeepCore_frontier_fibers_disjoint [DiscreteTopology Γ] (δ : ℝ) :
    Disjoint
      (OrbitSurface.projection Γ '' interior (dirichletLift Γ o (deepParabolicTruncation Γ δ)))
      (OrbitSurface.projection Γ '' frontier
        (dirichletLift Γ o (deepParabolicTruncation Γ δ))) := by
  have hc : IsClosed (dirichletLift Γ o (deepParabolicTruncation Γ δ)) :=
    isClosed_dirichletLift Γ o _
      (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Γ δ).isClosed_compl
  rw [hc.frontier_eq]
  exact actualDeepCore_interior_boundary_fibers_disjoint Γ o δ

end WP.Geometry.HyperbolicDirichlet
