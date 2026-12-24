import Papers.WP.Proof.Geometry.DirichletBoundary
import Papers.WP.Proof.Geometry.DirichletActualCore

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Over any compact quotient set, only the constructed finite true mover
set can contribute an actual Dirichlet boundary bisector. -/
theorem compact_frontier_finite_bisectors (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ frontier (dirichletCell Γ o) ∩ projection Γ ⁻¹' K ⊆
      ⋃ γ : (localMovers Γ o R).erase 1,
        {z : ℍ | dist z o = dist z ((γ : Γ) • o)} := by
  classical
  obtain ⟨R, hpos, he⟩ := compact_dirichletLift_finite_cut Γ o K hK
  refine ⟨R, hpos, ?_⟩
  rintro z ⟨hzF, hzK⟩
  have hzD := (isClosed_dirichletCell Γ o).frontier_subset hzF
  have hzLift : z ∈ dirichletLift Γ o K := ⟨hzD, hzK⟩
  rw [he] at hzLift
  have hzB := hzLift.1.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp ((frontier_dirichletCell_eq Γ o ▸ hzF).2)
  have hm : (γ : Γ) ∈ localMovers Γ o R := by
    rw [mem_localMovers]
    have ht := dist_triangle o z ((γ : Γ) • o)
    have hzR : dist z o ≤ R := hzB
    rw [dist_comm o z, ← hγ] at ht
    linarith
  exact mem_iUnion.mpr ⟨⟨γ, Finset.mem_erase.mpr ⟨γ.property, hm⟩⟩, hγ⟩

/-- The same original closed Dirichlet cell is an actual area fundamental
domain: true coverage and overlaps only along proved Poincare-null boundaries. -/
theorem isFundamentalDomain_dirichletCell (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) :
    IsFundamentalDomain Γ (dirichletCell Γ o) volume := by
  refine ⟨(isClosed_dirichletCell Γ o).measurableSet.nullMeasurableSet, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun z =>
      ⟨(nearestDeck Γ o z)⁻¹, nearest_inverse_mem_dirichletCell Γ o z⟩)
  · intro γ δ hne
    apply ((interiors_translates_disjoint Γ o hne).aedisjoint).congr
    · rw [interior_smul]
      exact (smul_set_ae_eq (μ := volume) γ).mpr (dirichletCell_ae_interior Γ o)
    · rw [interior_smul]
      exact (smul_set_ae_eq (μ := volume) δ).mpr (dirichletCell_ae_interior Γ o)

/-- The pre-existing intrinsic area of the actual quotient is exactly the
pushforward of original Poincare area restricted to this same Dirichlet cell. -/
theorem area_eq_map_restrict_dirichletCell (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) :
    area Γ = Measure.map (projection Γ) (volume.restrict (dirichletCell Γ o)) :=
  area_eq_map_restrict Γ (isFundamentalDomain_dirichletCell Γ o)

theorem area_eq_volume_dirichletLift (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ)
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K) :
    area Γ K = volume (dirichletLift Γ o K) := by
  rw [area_eq_map_restrict_dirichletCell Γ o, Measure.map_apply (measurable_projection Γ) hK,
    Measure.restrict_apply ((measurable_projection Γ) hK)]
  exact congrArg volume (inter_comm _ _)

theorem area_univ_eq_volume_dirichletCell (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) :
    area Γ univ = volume (dirichletCell Γ o) := by
  rw [area_eq_volume_dirichletLift Γ o _ MeasurableSet.univ]
  simp only [dirichletLift, preimage_univ, inter_univ]

theorem area_actualCore_eq_volume_lift (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) :
    area Γ (deepParabolicTruncation Γ (1 / 8)) = volume (actualCoreLift Γ o) :=
  area_eq_volume_dirichletLift Γ o _
    (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Γ
      (1 / 8)).isClosed_compl.measurableSet

end WP.Geometry.HyperbolicDirichlet
