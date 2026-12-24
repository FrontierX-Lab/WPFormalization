import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
universe u v
namespace WP.V5.Stage1.CapFunctional
open Set WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

/-- The actual cap-product value is the finite product of its SAME-G
single-vertex values. On the original subcritical interval this needs only
positive marking degrees, without a degree-two or fixed-box restriction. -/
theorem actual_cap_value_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1≤p i) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, 0≤L i t) (x : ℝ) (hx : x∈Ico (0 : ℝ) xCritical) :
    capProductValue P G b p L x=∏ i, singleBoundaryValue P G 0 (p i) (L i) x := by
  have hs := boundary_product_hasSum P G p (fun _ => 0) L hp hL x hx
  exact hs.tsum_eq

end WP.V5.Stage1.CapFunctional
