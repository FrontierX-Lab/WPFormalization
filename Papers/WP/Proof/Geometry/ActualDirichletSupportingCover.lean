import Papers.WP.Proof.Geometry.AffineFrontierSegments
import Papers.WP.Proof.Geometry.ActualDirichletVertexOrder

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual nonempty original contact facets form a genuine finite supporting-segment
cover of the whole frontier.  Labels remain actual elements of the original finite F. -/
theorem exists_dirichlet_supporting_segment_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∃ J : Finset F, ∃ a b : J → ℂ,
      frontier (fullKleinPolyhedron Γ o F) = ⋃ j : J, segment ℝ (a j) (b j) ∧
      ∀ j : J, (kleinComparisonAffine o (((j : F) : Γ) • o)).contLinear ≠ 0 ∧
        {w ∈ fullKleinPolyhedron Γ o F |
          kleinDistanceForm o (((j : F) : Γ) • o) w = 0} = segment ℝ (a j) (b j) ∧
        a j ∈ dirichletVertices Γ o F ∧ b j ∈ dirichletVertices Γ o F ∧
        segment ℝ (a j) (b j) ⊆ frontier (fullKleinPolyhedron Γ o F) ∧
        (∀ w ∈ fullKleinPolyhedron Γ o F,
          kleinDistanceForm o (((j : F) : Γ) • o) w ≤ 0) ∧
        (a j ≠ b j → Disjoint (openSegment ℝ (a j) (b j))
          (dirichletVertices Γ o F : Set ℂ)) := by
  let f : F → ℂ →ᴬ[ℝ] ℝ := fun i => kleinComparisonAffine o ((i : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  have hcompact : IsCompact (affineRegion f) := by
    rw [heq]
    exact isCompact_fullKleinPolyhedron Γ hf o F hD
  obtain ⟨J, a, b, hcover, hj⟩ := exists_finite_affine_frontier_cover f hcompact
  refine ⟨J, a, b, ?_, ?_⟩
  · simpa only [heq] using hcover
  · intro j
    obtain ⟨hnz, hc, ha, hb, hs, hdis⟩ := hj j
    refine ⟨hnz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [affineContact, heq, f, kleinComparisonAffine_apply] using hc
    · exact (mem_dirichletVertices_iff Γ o F _).mpr (by simpa only [heq] using ha)
    · exact (mem_dirichletVertices_iff Γ o F _).mpr (by simpa only [heq] using hb)
    · simpa only [heq] using hs
    · intro w hw
      exact hw ((j : F) : Γ) (j : F).2
    · intro hab
      simpa only [coe_dirichletVertices, ← heq] using hdis hab

/-- Endpoints of every actual supporting segment are members of the same complete actual
argument-sorted enumeration.  Adjacency in that order is not asserted by this lemma. -/
theorem supporting_segment_endpoints_have_order_indices (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (a b : ℂ)
    (ha : a ∈ dirichletVertices Γ o F) (hb : b ∈ dirichletVertices Γ o F) :
    ∃ i j : Fin (dirichletVertices Γ o F).card,
      a = orderedDirichletVertex Γ o F hD i ∧ b = orderedDirichletVertex Γ o F hD j := by
  have hia : a ∈ Set.range (orderedDirichletVertex Γ o F hD) := by
    rw [orderedDirichletVertex_range]
    exact ha
  have hib : b ∈ Set.range (orderedDirichletVertex Γ o F hD) := by
    rw [orderedDirichletVertex_range]
    exact hb
  obtain ⟨i, hi⟩ := hia
  obtain ⟨j, hj⟩ := hib
  exact ⟨i, j, hi.symm, hj.symm⟩

/-- A finite original-constraint supporting-segment cover at a constructed actual eighth-core
center, with genuine finite vertices and no ideal-point deletion. -/
theorem exists_actual_dirichlet_supporting_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, dirichletCell Γ o = finiteDirichletRegion Γ o F ∧
        ∃ J : Finset F, ∃ a b : J → ℂ,
          frontier (fullKleinPolyhedron Γ o F) = ⋃ j : J, segment ℝ (a j) (b j) ∧
          ∀ j : J,
            {w ∈ fullKleinPolyhedron Γ o F |
              kleinDistanceForm o (((j : F) : Γ) • o) w = 0} = segment ℝ (a j) (b j) ∧
            a j ∈ dirichletVertices Γ o F ∧ b j ∈ dirichletVertices Γ o F ∧
            segment ℝ (a j) (b j) ⊆ frontier (fullKleinPolyhedron Γ o F) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  obtain ⟨J, a, b, hcover, hj⟩ := exists_dirichlet_supporting_segment_cover Γ hf o F hD
  refine ⟨o, ho, F, hD, J, a, b, hcover, ?_⟩
  intro j
  exact ⟨(hj j).2.1, (hj j).2.2.1, (hj j).2.2.2.1, (hj j).2.2.2.2.1⟩

end WP.Geometry.HyperbolicDirichlet
