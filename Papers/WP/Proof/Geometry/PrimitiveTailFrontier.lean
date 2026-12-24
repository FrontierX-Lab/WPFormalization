import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The true entire closed eighth-cusp lift, indexed by its actual original
matrix rather than by a possibly redundant conjugator. -/
def closedCuspLift (Γ : Subgroup SL(2, ℝ)) (γ : Γ) : Set ℍ :=
  {z | dist z ((γ : SL(2, ℝ)) • z) ≤ 1 / 4}

theorem closedCuspLift_eq_closure (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    closedCuspLift Γ γ = closure (displacementRegion γ (1 / 8)) := by
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ hγ
  rw [closure_parabolic_displacementRegion P γ q hform hq (1 / 8) (by norm_num)]
  norm_num [closedCuspLift]

theorem frontier_eighth_displacementRegion (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    frontier (displacementRegion γ (1 / 8)) =
      {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = 1 / 4} := by
  rw [(isOpen_displacementRegion γ (1 / 8)).frontier_eq,
    ← closedCuspLift_eq_closure Γ γ hγ]
  ext z
  change (dist z ((γ : SL(2, ℝ)) • z) ≤ 1 / 4 ∧
    ¬dist z ((γ : SL(2, ℝ)) • z) < 2 * (1 / 8)) ↔
      dist z ((γ : SL(2, ℝ)) • z) = 1 / 4
  constructor <;> intro h
  · push Not at h
    linarith
  · exact ⟨h.le, by linarith⟩

/-- Membership of the original projected parabolic thin locus produces a
true primitive small mover at this very lift, including the actual conjugation. -/
theorem exists_primitive_small_mover_at_lift (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ parabolicThinPart Γ e) :
    ∃ β : Γ, β ∈ primitiveParabolics Γ ∧ z ∈ displacementRegion β e := by
  obtain ⟨w, hwz, δ, hδne, hδt, hδsmall⟩ := hz
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hwz
  let η : Γ := a * δ * a⁻¹
  have hηne : η ≠ 1 := by
    intro he
    apply hδne
    apply (MulAut.conj a).injective
    simpa only [MulAut.conj_apply, map_one] using he
  have hηt : |Matrix.trace (η : SL(2, ℝ)).val| = 2 := by
    change |Matrix.trace (((a : SL(2, ℝ)) * (δ : SL(2, ℝ)) *
      (a : SL(2, ℝ))⁻¹).val)| = 2
    rw [trace_conjugate]
    exact hδt
  have hηsmall : z ∈ displacementRegion η e := by
    change dist z ((η : SL(2, ℝ)) • z) < 2 * e
    rw [← ha]
    change dist ((a : SL(2, ℝ)) • w)
      ((((a : SL(2, ℝ)) * (δ : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹)) •
        ((a : SL(2, ℝ)) • w)) < _
    simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
      using hδsmall
  exact primitive_cusp_covers_parabolic_small_mover Γ η hηne hηt e z hηsmall

/-- Only a primitive parabolic boundary displacement is used here. Short
hyperbolic movers in the core are not excluded. -/
theorem projection_mem_core_of_parabolic_boundary (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (z : ℍ) (hz : dist z ((γ : SL(2, ℝ)) • z) = 1 / 4) :
    OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ (1 / 8) := by
  intro hthin
  obtain ⟨β, hβ, hzβ⟩ := exists_primitive_small_mover_at_lift Γ (1 / 8) z hthin
  have hc := deck_commute_of_small_displacement Γ γ β z (by linarith [hz])
    (by change dist z ((β : SL(2, ℝ)) • z) < 2 * (1 / 8) at hzβ; linarith)
  rcases primitive_parabolic_eq_or_inv_of_commute Γ γ β hγ.1 hγ.2.1 hγ.2.2
    hβ.1 hβ.2.2 hc with he | he
  · change dist z ((β : SL(2, ℝ)) • z) < 2 * (1 / 8) at hzβ
    rw [he] at hzβ
    linarith
  · rw [he] at hzβ
    have hh : z ∈ displacementRegion γ (1 / 8) := by
      simpa only [Subgroup.coe_inv, displacementRegion_inv] using hzβ
    change dist z ((γ : SL(2, ℝ)) • z) < 2 * (1 / 8) at hh
    linarith

end WP.Geometry.HyperbolicDirichlet
