import Papers.WP.Proof.Local.AngularSimplexVariance
import Papers.WP.Proof.Local.AngularTriangleLimit

/-! The regularized angular energy has a finite Bessel limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


theorem angularEnergy_limit :
    Tendsto angularEnergy (𝓝[>] 0)
      (𝓝 (Real.pi^2 * J1 firstJ₀Zero / (3 * firstJ₀Zero))) := by
  have ht := triangleMass_limit.div_const 3
  rw [triangleMass_base, div_div, mul_comm firstJ₀Zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (angularEnergy_eq_cyclic he).symm

end WP.V5.Brownian.StationaryAnalytic
