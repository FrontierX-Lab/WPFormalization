import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Endpoint
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation

/-! The finite product of actual unstable cap values at the critical radius. -/
noncomputable section
set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology
universe u v

namespace WP.V5.FixedGenusConvolution
open WP WP.External WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.BoundaryGraph
  WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails

/-- The endpoint of the genuine unstable WP product is the product of the
individual critical values. A finite product can include no caps. -/
theorem actual_unstable_cap_endpoint_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (q : Fin b → ℕ) (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (K : ∀ i, Fin (q i) → ℝ)
    (hK : ∀ i j, K i j ∈ Icc (0:ℝ) L₀) :
    capProductValue P G b q K xCritical = ∏ i, singleBoundaryValue P G 0 (q i) (K i) xCritical := by
  unfold capProductValue capProductSeries
  apply HasSum.tsum_eq
  apply formal_product_hasSum Finset.univ _ _ _ Analysis.xCritical_pos_parameter.le
  · intro i _ n
    simpa only [boundarySeries, PowerSeries.coeff_mk] using
      (boundary_coefficient_sandwich P G 0 (q i) (hq i) (K i) (fun j => (hK i j).1) n).1
  · intro i _
    simpa only [boundarySeries, PowerSeries.coeff_mk, singleBoundaryValue] using
      (planar_bounded_boundary_critical_summable P G (q i) (hq i) (hq2 i) L₀ hL₀ (K i) (hK i)).hasSum

end WP.V5.FixedGenusConvolution
