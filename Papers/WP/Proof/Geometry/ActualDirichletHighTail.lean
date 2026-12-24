import Papers.WP.Proof.Geometry.DirichletHighTailFacets
import Papers.WP.Proof.Geometry.ActualCoreRetraction

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The true primitive-parabolic producer supplies the real signed frame and
nonzero period as well as the finite actual high-tail comparison theorem. -/
theorem exists_primitive_dirichlet_high_tail_facets (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      ∃ Y : ℝ, |q| / (2 * Real.sinh (1 / 8)) < Y ∧ ∃ Fhigh : Finset Γ,
        ∀ z : ℍ, Y < (P⁻¹ • z).im →
          (z ∈ dirichletCell Γ o ↔ ∀ a ∈ Fhigh, dist z o ≤ dist z (a • o)) := by
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ hγ
  exact ⟨P, q, hq, hform, exists_dirichlet_high_tail_facets Γ o ho γ hγ P q hq hform⟩

/-- Choose an actual core center using the already constructed actual core
retraction. Every primitive cusp then has a genuine finite high-tail cut for
the same original cell and the same original finite-area orbit surface. -/
theorem exists_actual_center_all_primitive_high_tails (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∀ γ : Γ, γ ∈ primitiveParabolics Γ →
        ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
          (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
          ∃ Y : ℝ, |q| / (2 * Real.sinh (1 / 8)) < Y ∧ ∃ Fhigh : Finset Γ,
            ∀ z : ℍ, Y < (P⁻¹ • z).im →
              (z ∈ dirichletCell Γ o ↔ ∀ a ∈ Fhigh, dist z o ≤ dist z (a • o)) := by
  obtain ⟨p, hp⟩ := nonempty_actualCore Γ hf
  obtain ⟨o, rfl⟩ := OrbitSurface.projection_surjective Γ p
  exact ⟨o, hp, fun γ hγ => exists_primitive_dirichlet_high_tail_facets Γ o hp γ hγ⟩

end WP.Geometry.HyperbolicDirichlet
