import Papers.WP.Proof.Local.MarkedRankJoint

/-! Joint Fourier convergence on the original ranks with the induced label scale. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open WP.V5.Brownian.TangentCoding
local instance snakeRankSpace : MeasurableSpace C(I, ℝ) := borel _
local instance snakeRankBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem original_rank_joint_characteristic {k : ℕ} (s x : Fin k → I) (d b : Fin k → ℝ) :
    Tendsto (fun n : ℕ => ∫ t, linearTest s d
      (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t) *
      rankPhase b x (n+1) t ∂ChildLaw.conditionedChild (n+1))
      atTop (𝓝 (∫ p : C(I, ℝ) × C(I, ℝ),
        linearTest s d (originalBCContourHeightScale • p.1) *
        linearTest x b (labelRatio • p.2)
          ∂(unitSnakePairLaw : Measure (C(I, ℝ) × C(I, ℝ))))) := by
  rw [← rank_joint_eq]
  exact rank_arity_limit b x
    (fun f => linearTest s d (originalOrdinaryPhysicalArityScale • f))
    ((continuous_linearTest _ _).comp (continuous_const_smul _))
    (fun _ => (linearTest_norm _ _ _).le)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
