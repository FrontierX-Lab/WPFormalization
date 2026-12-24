import Papers.WP.Proof.Geometry.PrimitiveTailFrontier
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.Geometry.DirichletActualCore

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- A true closed cusp lift meeting D crosses its own genuine horocycle on
the compact Dirichlet core. The path is an interval of an actual isometric
Poincare real line contained in the same D. -/
theorem closedCuspLift_meets_core_of_meets_cell (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (z : ℍ)
    (hzD : z ∈ dirichletCell Γ o) (hzH : z ∈ closedCuspLift Γ γ) :
    ∃ w : ℍ, w ∈ actualCoreLift Γ o ∧ w ∈ frontier (displacementRegion γ (1 / 8)) := by
  have hstart : (1 / 4 : ℝ) ≤ dist o ((γ : SL(2, ℝ)) • o) := by
    apply le_of_not_gt
    intro hh
    exact ho ⟨o, rfl, γ, hγ.1, hγ.2.1, by linarith⟩
  obtain ⟨σ, a, b, hσ, ha, hb, hσD⟩ := exists_isometric_interval_dirichletCell Γ o o z
    (center_mem_dirichletCell Γ o) hzD
  let : PreconnectedSpace (uIcc a b) := Subtype.preconnectedSpace isPreconnected_uIcc
  let t₀ : uIcc a b := ⟨a, left_mem_uIcc⟩
  let t₁ : uIcc a b := ⟨b, right_mem_uIcc⟩
  let f : uIcc a b → ℝ := fun t => dist (σ t.val) ((γ : SL(2, ℝ)) • σ t.val)
  have hc : Continuous (fun t : uIcc a b => σ t.val) :=
    hσ.continuous.comp continuous_subtype_val
  have hf : Continuous f := hc.dist ((isometry_smul ℍ (γ : SL(2, ℝ))).continuous.comp hc)
  have h₀ : 1 / 4 ≤ f t₀ := by simpa only [f, t₀, ha] using hstart
  have h₁ : f t₁ ≤ 1 / 4 := by
    simpa only [f, t₁, hb, closedCuspLift, mem_ofPred_eq] using hzH
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₀ hf ⟨h₁, h₀⟩
  have hwD : σ t.val ∈ dirichletCell Γ o := hσD ⟨t.val, t.property, rfl⟩
  have hwC := projection_mem_core_of_parabolic_boundary Γ γ hγ (σ t.val) ht
  refine ⟨σ t.val, ⟨hwD, hwC⟩, ?_⟩
  rw [frontier_eighth_displacementRegion Γ γ hγ]
  exact ht

theorem closedCuspLift_meets_cell_iff_core (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    (closedCuspLift Γ γ ∩ dirichletCell Γ o).Nonempty ↔
      (closedCuspLift Γ γ ∩ actualCoreLift Γ o).Nonempty := by
  constructor
  · rintro ⟨z, hzH, hzD⟩
    obtain ⟨w, hwC, hwF⟩ := closedCuspLift_meets_core_of_meets_cell Γ o ho γ hγ z hzD hzH
    rw [frontier_eighth_displacementRegion Γ γ hγ] at hwF
    exact ⟨w, (show dist w ((γ : SL(2, ℝ)) • w) = 1 / 4 from hwF).le, hwC⟩
  · rintro ⟨z, hzH, hzC⟩
    exact ⟨z, hzH, hzC.1⟩

end WP.Geometry.HyperbolicDirichlet
