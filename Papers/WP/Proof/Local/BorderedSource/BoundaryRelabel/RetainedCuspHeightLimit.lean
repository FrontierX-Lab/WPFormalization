import Papers.WP.Proof.Topology.CuspHeightRayStrip

/-! The original height compression approaches the same finite marked
neck circle along every true radial ray of the retained unbounded cusp. -/

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Topology

namespace WP.Geometry.HyperbolicCusps.PushIn

/-- Taking the original cusp height to infinity returns the upper end
of the half-open compressed height strip. -/
theorem heightCompress_tendsto_top (A B : ℝ) :
    Tendsto (heightCompress A B) atTop (𝓝 B) := by
  have h := tendsto_atTop_add_const_right atTop (B-A-A) tendsto_id
  have hi : Tendsto (fun y : ℝ => ((B-A) + (y-A))⁻¹) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp h).congr'
    exact Eventually.of_forall fun y => by simp only [Function.comp_apply,id_eq]; congr 1 <;> ring
  have hLim := (hi.const_mul ((B-A)^2)).const_sub B
  have hEq : heightCompress A B =ᶠ[atTop]
      (fun y => B - (B-A)^2 * ((B-A)+(y-A))⁻¹) := by
    filter_upwards [eventually_ge_atTop (2*A-B+1)] with y hy
    have hp : 0 < (B-A)+(y-A) := by linarith
    unfold heightCompress
    field_simp [hp.ne']
    ring
  exact (by simpa only [mul_zero,sub_zero] using hLim.congr' hEq.symm)

#print axioms heightCompress_tendsto_top

end WP.Geometry.HyperbolicCusps.PushIn
