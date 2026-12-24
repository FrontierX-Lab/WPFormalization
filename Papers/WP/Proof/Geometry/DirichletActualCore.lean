import Papers.WP.Proof.Geometry.DirichletCompactLift
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual lift of the exact pre-existing one-eighth core, in the same
original quotient and original Dirichlet cell. -/
def actualCoreLift (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : Set ℍ :=
  dirichletLift Γ o (deepParabolicTruncation Γ (1 / 8))

theorem isCompact_actualCoreLift (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) :
    IsCompact (actualCoreLift Γ o) :=
  isCompact_dirichletLift Γ o _ (isCompact_deepParabolicTruncation Γ hf (1 / 8) (by norm_num))

theorem projection_image_actualCoreLift (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) : OrbitSurface.projection Γ '' actualCoreLift Γ o =
      deepParabolicTruncation Γ (1 / 8) := projection_image_dirichletLift Γ o _

theorem actualCoreLift_finite_cut (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) :
    ∃ R : ℝ, 0 < R ∧ actualCoreLift Γ o =
      (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ (1 / 8) ∩ closedBall o R) ∩
        {z | ∀ γ ∈ localMovers Γ o R, dist z o ≤ dist z (γ • o)} :=
  compact_dirichletLift_finite_cut Γ o _
    (isCompact_deepParabolicTruncation Γ hf (1 / 8) (by norm_num))

end WP.Geometry.HyperbolicDirichlet
