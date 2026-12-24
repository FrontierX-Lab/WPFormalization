import Papers.WP.Proof.Coefficients.V5EndpointRoot.RootRatio
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ParentSaddle

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.EndpointRoot
open Set Filter WP.RandomGeometry
open scoped Topology

/-- A direct statement about the existing computed parent saddle, with no
independently supplied root or saddle-equation field. -/
theorem root_derivative_at_primitive_saddle (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop) :
    Tendsto (fun j =>
      ((iteratedDeriv 2 (Phi P (gs j)) (primitiveSaddleX (gs j) (ns j))).re /
        (iteratedDeriv 1 (Phi P (gs j)) (primitiveSaddleX (gs j) (ns j))).re) /
          ((ns j : ℝ) / primitiveSaddleX (gs j) (ns j))) atTop (𝓝 1) := by
  apply root_derivative_all_diverging P gs ns _ hg hn
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hgj hnj
  exact BoundaryGraph.literal_parent_saddle_spec (gs j) (ns j) hgj hnj

end WP.V5.Stage1.EndpointRoot
