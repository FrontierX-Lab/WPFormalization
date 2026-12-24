import Papers.WP.Proof.Geometry.ActualKleinSideRelation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

/-- A genuine finite vertex, as a point of the actual open Klein cell. -/
def actualFiniteVertexPoint (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) : actualKleinCell Γ o F :=
  ⟨orderedDirichletVertex Γ o F hD i,
    (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1, hi⟩

/-- Each true ν step is one original side map, including its finite endpoint. -/
theorem actual_vertex_cycle_side_eqv (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) (k : ℕ) :
    EqvGen (actualSideStep Γ o F hD hf)
      (actualFiniteVertexPoint Γ o F hD i hi)
      (actualFiniteVertexPoint Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)
        ((actualVertexCycle_types Γ hf o F hD i k).1.mpr hi)) := by
  induction k with
  | zero => exact EqvGen.refl _
  | succ k ih =>
    apply EqvGen.trans _ _ _ ih
    apply EqvGen.rel
    refine ⟨(actualVertexCycle Γ hf o F hD)^[k] i, left_mem_segment ℝ _ _, ?_⟩
    change orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k+1] i) = _
    rw [Function.iterate_succ_apply', actualVertexCycle_apply]
    exact (actualEdgePairing_endpoints_reverse Γ hf o F hD _).1.symm

/-- A real inverse-label transport in the closed original cell is the same partial map
in the original Klein coordinates. -/
theorem actualSideStep_of_transport (z w : dirichletCell Γ o)
    (i : Fin (dirichletVertices Γ o F).card)
    (hz : klein z ∈ actualCyclicEdge Γ o F hD i)
    (hw : (w : ℍ) = (actualEdgeLabel Γ hf o F hD i)⁻¹ • (z : ℍ)) :
    actualSideStep Γ o F hD hf (actualKleinCellHomeomorph Γ o F hD z)
      (actualKleinCellHomeomorph Γ o F hD w) := by
  refine ⟨i, hz, ?_⟩
  change klein (w : ℍ) = kleinAction _ (klein (z : ℍ))
  rw [kleinAction_klein, hw]
  rfl

/-- The complete Γ-orbit of a finite vertex produces equivalence under the actual
partial side maps; no orbit/fiber identification is assumed. -/
theorem finite_vertex_projection_fiber_sideEqv (z w : dirichletCell Γ o)
    (hv : klein z ∈ dirichletVertices Γ o F)
    (hproj : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) :
    EqvGen (actualSideStep Γ o F hD hf)
      (actualKleinCellHomeomorph Γ o F hD z)
      (actualKleinCellHomeomorph Γ o F hD w) := by
  classical
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hproj
  have hinc : a⁻¹ ∈ incidentTiles Γ o (z : ℍ) := by
    apply (mem_incidentTiles Γ o z a⁻¹).mpr
    change (z : ℍ) ∈ a⁻¹ • dirichletCell Γ o
    apply mem_smul_set_iff_inv_smul_mem.mpr
    simpa only [inv_inv, ha] using w.property
  have hwv : klein w ∈ dirichletVertices Γ o F := by
    have hh := (incident_inverse_is_finite_vertex Γ hf o F hD z z.property hv a⁻¹ hinc).2
    simpa only [inv_inv, ha] using hh
  obtain ⟨i, hi⟩ : ∃ i, orderedDirichletVertex Γ o F hD i = klein z := by
    exact (Set.ext_iff.mp (orderedDirichletVertex_range Γ o F hD) _).mpr hv
  obtain ⟨j, hj⟩ : ∃ j, orderedDirichletVertex Γ o F hD j = klein w := by
    exact (Set.ext_iff.mp (orderedDirichletVertex_range Γ o F hD) _).mpr hwv
  have h1 : (1 : Γ) ∈ incidentTiles Γ o (z : ℍ) := by
    apply (mem_incidentTiles Γ o z 1).mpr
    simpa only [dirichletTile, one_smul] using z.property
  let γ : incidentTiles Γ o (z : ℍ) := ⟨1, h1⟩
  have hid : incidentVertexIndex Γ hf o F hD z z.property hv γ = i := by
    have he := incidentVertexIndex_spec Γ hf o F hD z z.property hv γ
    change klein ((1 : Γ)⁻¹ • (z : ℍ)) = _ at he
    simp only [inv_one, one_smul] at he
    exact orderedDirichletVertex_injective Γ o F hD (he.symm.trans hi.symm)
  have hjmem : j ∈ vertexOrbitIndices Γ o F hD z := by
    exact (mem_vertexOrbitIndices Γ o F hD z j).mpr ⟨a, by rw [ha, hj]⟩
  obtain ⟨k, _, hk⟩ :=
    (actual_vertex_orbit_iff_iterate_before_period Γ hf o F hD z z.property hv γ j).mp hjmem
  rw [hid] at hk
  have hfinite : ‖orderedDirichletVertex Γ o F hD i‖ < 1 := hi ▸ klein_norm_lt_one z
  have heq := actual_vertex_cycle_side_eqv Γ hf o F hD i hfinite k
  convert heq using 1
  · exact Subtype.ext hi.symm
  · exact Subtype.ext (by
      change klein (w : ℍ) = orderedDirichletVertex Γ o F hD
        ((actualVertexCycle Γ hf o F hD)^[k] i)
      rw [hk, hj])

/-- A nonvertex original representative has at most a single true side identification. -/
theorem nonvertex_projection_fiber_sideEqv (z w : dirichletCell Γ o)
    (hv : klein z ∉ dirichletVertices Γ o F)
    (hproj : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) :
    EqvGen (actualSideStep Γ o F hD hf)
      (actualKleinCellHomeomorph Γ o F hD z)
      (actualKleinCellHomeomorph Γ o F hD w) := by
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hproj
  by_cases ha1 : a = 1
  · have he : z = w := Subtype.ext (by simpa only [ha1, one_smul] using ha)
    subst w
    exact EqvGen.refl _
  · have hw : (a⁻¹)⁻¹ • (z : ℍ) ∈ dirichletCell Γ o := by
      simpa only [inv_inv, ha] using w.property
    obtain ⟨i, hi, hlabel⟩ := nonvertex_overlap_actual_open_edge Γ o F hD hf z z.property hv
      a⁻¹ (inv_ne_one.mpr ha1) hw
    apply EqvGen.rel
    apply actualSideStep_of_transport Γ hf o F hD z w i (openSegment_subset_segment ℝ _ _ hi)
    rw [← hlabel, inv_inv]
    exact ha.symm

/-- Exact equality of the original side-generated relation and the actual orbit fiber. -/
theorem actual_sideEqv_iff_projection (w w' : actualKleinCell Γ o F) :
    EqvGen (actualSideStep Γ o F hD hf) w w' ↔
      actualKleinProjection Γ o F hD w = actualKleinProjection Γ o F hD w' := by
  constructor
  · exact actualSideEqv_projection Γ o F hD hf
  · intro hp
    let e := actualKleinCellHomeomorph Γ o F hD
    change OrbitSurface.projection Γ (e.symm w) = OrbitSurface.projection Γ (e.symm w') at hp
    have he : EqvGen (actualSideStep Γ o F hD hf) (e (e.symm w)) (e (e.symm w')) := by
      by_cases hv : klein (e.symm w) ∈ dirichletVertices Γ o F
      · exact finite_vertex_projection_fiber_sideEqv Γ hf o F hD _ _ hv hp
      · exact nonvertex_projection_fiber_sideEqv Γ hf o F hD _ _ hv hp
    simpa only [e.apply_symm_apply] using he

end WP.Geometry.HyperbolicDirichlet
