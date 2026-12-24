import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothSubscale.Restriction
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalSubscale.Actual

/-! Reuse the existing explicit finite-threshold slow diagonal; no radius
or threshold monotonicity is assumed. -/
noncomputable section
open Filter
open scoped Topology
namespace WP.V5.Brownian.BC.SmoothSubscale
open PhysicalSubscale PhysicalLabelCutoff

lemma smooth_stage_error_tendsto (K : ℝ) :
    Tendsto (fun m : ℕ => K*twoThirds (smallAlpha m)+smallAlpha m) atTop (𝓝 0) := by
  have hh := ((smallAlpha_tendsto.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).const_mul K).add
    smallAlpha_tendsto
  simpa only [twoThirds,Real.zero_rpow (by norm_num : (2:ℝ)/3≠0),mul_zero,zero_add] using hh

end WP.V5.Brownian.BC.SmoothSubscale
