import Papers.WP.Proof.Geometry.ActualFiniteVertexNearestSites

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Incidence at a genuine finite vertex preserves the corner in the original inverse tile.
The corner condition follows from three true nearest sites, rather than being assumed. -/
theorem incident_inverse_is_finite_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : Γ) (hγ : γ ∈ incidentTiles Γ o z) :
    γ⁻¹ • z ∈ dirichletCell Γ o ∧ klein (γ⁻¹ • z) ∈ dirichletVertices Γ o F := by
  have hw : γ⁻¹ • z ∈ dirichletCell Γ o := by
    have hm := (mem_incidentTiles Γ o z γ).mp hγ
    exact mem_smul_set_iff_inv_smul_mem.mp hm
  refine ⟨hw, (finite_vertex_iff_three_nearest_sites Γ hf o F hD _ hw).mpr ?_⟩
  rw [nearestOrbitSites_card_inv_smul]
  exact (finite_vertex_iff_three_nearest_sites Γ hf o F hD z hz).mp hv

/-- The inverse of each actual incident element identifies one unique original ordered
finite vertex. No corner list or inverse-index assignment is an input. -/
theorem exists_unique_incident_vertex_index (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : Γ) (hγ : γ ∈ incidentTiles Γ o z) :
    ∃! j : Fin (dirichletVertices Γ o F).card,
      klein (γ⁻¹ • z) = orderedDirichletVertex Γ o F hD j := by
  have hw := (incident_inverse_is_finite_vertex Γ hf o F hD z hz hv γ hγ).2
  have hrange : klein (γ⁻¹ • z) ∈ Set.range (orderedDirichletVertex Γ o F hD) := by
    rw [orderedDirichletVertex_range]
    exact hw
  obtain ⟨j, hj⟩ := hrange
  refine ⟨j, hj.symm, ?_⟩
  intro k hk
  exact orderedDirichletVertex_injective Γ o F hD (hk.symm.trans hj.symm)

/-- The true finite ordered vertex indices lying in the original Γ orbit of z. -/
def vertexOrbitIndices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (z : ℍ) : Finset (Fin (dirichletVertices Γ o F).card) := by
  classical
  exact Finset.univ.filter (fun j => ∃ a : Γ, klein (a • z) = orderedDirichletVertex Γ o F hD j)

@[simp] theorem mem_vertexOrbitIndices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (j : Fin (dirichletVertices Γ o F).card) :
    j ∈ vertexOrbitIndices Γ o F hD z ↔
      ∃ a : Γ, klein (a • z) = orderedDirichletVertex Γ o F hD j := by
  classical
  simp only [vertexOrbitIndices, Finset.mem_filter, Finset.mem_univ, true_and]

def incidentVertexIndex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : Fin (dirichletVertices Γ o F).card :=
  Classical.choose (exists_unique_incident_vertex_index Γ hf o F hD z hz hv γ γ.2).exists

theorem incidentVertexIndex_spec (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    klein ((γ : Γ)⁻¹ • z) =
      orderedDirichletVertex Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) :=
  Classical.choose_spec (exists_unique_incident_vertex_index Γ hf o F hD z hz hv γ γ.2).exists

/-- Freeness makes the inverse-transport index assignment injective in the actual group. -/
theorem incidentVertexIndex_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    Function.Injective (incidentVertexIndex Γ hf o F hD z hz hv) := by
  intro γ δ he
  have hh := (incidentVertexIndex_spec Γ hf o F hD z hz hv γ).trans
    ((congrArg (orderedDirichletVertex Γ o F hD) he).trans
      (incidentVertexIndex_spec Γ hf o F hD z hz hv δ).symm)
  apply Subtype.ext
  apply inv_injective
  exact IsCancelSMul.right_cancel (γ : Γ)⁻¹ (δ : Γ)⁻¹ z (klein_injective hh)

/-- Every actual vertex in the original Γ orbit occurs as the inverse vertex of an
incident tile; the action witness itself constructs the incident element. -/
theorem incidentVertexIndex_surjective_on_orbit (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (j : Fin (dirichletVertices Γ o F).card) (hj : j ∈ vertexOrbitIndices Γ o F hD z) :
    ∃ γ : incidentTiles Γ o z, incidentVertexIndex Γ hf o F hD z hz hv γ = j := by
  obtain ⟨a, ha⟩ := (mem_vertexOrbitIndices Γ o F hD z j).mp hj
  have hPF : klein (a • z) ∈ fullKleinPolyhedron Γ o F := by
    rw [ha]
    exact (orderedDirichletVertex_mem_extremePoints Γ o F hD j).1
  have hw : a • z ∈ dirichletCell Γ o := by
    rw [hD]
    intro δ hδ
    exact (dist_le_iff_klein_halfplane o (δ • o) (a • z)).mpr (hPF δ hδ)
  have hm : a⁻¹ ∈ incidentTiles Γ o z := by
    rw [mem_incidentTiles, dirichletTile, mem_smul_set_iff_inv_smul_mem]
    simpa only [inv_inv] using hw
  let γ : incidentTiles Γ o z := ⟨a⁻¹, hm⟩
  have hs : klein (a • z) =
      orderedDirichletVertex Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
    simpa only [γ, inv_inv] using incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  exact ⟨γ, orderedDirichletVertex_injective Γ o F hD (hs.symm.trans ha)⟩

/-- The actual incidence/orbit bijection, with the original inverse action specifying it. -/
def incidentVertexEquiv (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    incidentTiles Γ o z ≃ vertexOrbitIndices Γ o F hD z := by
  let f : incidentTiles Γ o z → vertexOrbitIndices Γ o F hD z := fun γ =>
    ⟨incidentVertexIndex Γ hf o F hD z hz hv γ,
      (mem_vertexOrbitIndices Γ o F hD z _).mpr
        ⟨(γ : Γ)⁻¹, incidentVertexIndex_spec Γ hf o F hD z hz hv γ⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro γ δ hh
    exact incidentVertexIndex_injective Γ hf o F hD z hz hv (congrArg Subtype.val hh)
  · intro j
    obtain ⟨γ, hγ⟩ := incidentVertexIndex_surjective_on_orbit Γ hf o F hD z hz hv j j.2
    exact ⟨γ, Subtype.ext hγ⟩

theorem incidentVertexEquiv_spec (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((γ : Γ)⁻¹ : Γ) : SL(2, ℝ))) (klein z) =
      orderedDirichletVertex Γ o F hD (incidentVertexEquiv Γ hf o F hD z hz hv γ) := by
  rw [kleinAction_klein]
  exact incidentVertexIndex_spec Γ hf o F hD z hz hv γ

theorem incident_card_eq_vertex_orbit_card (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    (incidentTiles Γ o z).card = (vertexOrbitIndices Γ o F hD z).card := by
  simpa using Fintype.card_congr (incidentVertexEquiv Γ hf o F hD z hz hv)

/-- Same actual-core center and polygon: true nearest-site vertex classification and an
inverse-action incidence/orbit bijection, constructed on the original finite vertices. -/
theorem exists_actual_finite_vertex_incidence (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ z : ℍ, z ∈ dirichletCell Γ o →
          (klein z ∈ dirichletVertices Γ o F ↔ 3 ≤ (nearestOrbitSites Γ o z).card) ∧
          (klein z ∈ dirichletVertices Γ o F →
            ∃ e : incidentTiles Γ o z ≃ vertexOrbitIndices Γ o F hD z,
              ∀ γ : incidentTiles Γ o z,
                kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((γ : Γ)⁻¹ : Γ) : SL(2, ℝ)))
                  (klein z) = orderedDirichletVertex Γ o F hD (e γ)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, ?_⟩
  intro z hz
  refine ⟨finite_vertex_iff_three_nearest_sites Γ hf o F hD z hz, ?_⟩
  intro hv
  exact ⟨incidentVertexEquiv Γ hf o F hD z hz hv,
    incidentVertexEquiv_spec Γ hf o F hD z hz hv⟩

end WP.Geometry.HyperbolicDirichlet
