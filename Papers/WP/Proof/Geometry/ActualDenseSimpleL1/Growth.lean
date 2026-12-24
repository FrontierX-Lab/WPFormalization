import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Sequential
import Papers.WP.Proof.RandomGeometry.GeneralPlanarNonstarNumerics

/-! Growth consequences at the actual diverging-genus cusp endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
namespace WP.V5.DenseSimple
open Filter WP.External WP.RandomGeometry

theorem cusps_tendsto (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto ns atTop atTop := by
  have ht : Tendsto (fun i => (ns i : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hd
    filter_upwards [hg.eventually_ge_atTop 1] with i hi
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hi)
  exact tendsto_natCast_atTop_iff.mp ht

theorem inverse_density_tendsto_zero (gs ns : ℕ → ℕ)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_div] using
    (tendsto_inv_atTop_zero.comp hd :
      Tendsto (fun i => ((ns i : ℝ) / (gs i : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)))

end WP.V5.DenseSimple
