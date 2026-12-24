import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusWindow

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.ExceptionalBridge
open Set Filter WP.V5.DenseShifts
open scoped Topology

/-- Both actual critical units are at most two on one common physical
interval. Neither an asymptotic scale nor a variance estimate is assumed. -/
theorem unit_window :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < xCritical ∧ ∀ x ∈ Ioo x₀ xCritical,
      (1-x/xCritical)*Psi x ≤ 2 ∧
      (1-x/xCritical)^2*euler Psi x ≤ 2 := by
  have hm := epsilon_mean_critical.eventually (eventually_lt_nhds (by norm_num : (5/4 : ℝ)<2))
  have hv := epsilon_sq_variance_critical.eventually (eventually_lt_nhds (by norm_num : (5/4 : ℝ)<2))
  have he : ∀ᶠ x in 𝓝[<] xCritical,
      (1-x/xCritical)*Psi x ≤ 2 ∧ (1-x/xCritical)^2*euler Psi x ≤ 2 := by
    filter_upwards [hm,hv] with x hxm hxv
    exact ⟨hxm.le,hxv.le⟩
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp he
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx0 : 0 < x₀ := (half_pos Analysis.xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hxc : x₀ < xCritical := max_lt_iff.mpr
    ⟨half_lt_self Analysis.xCritical_pos_parameter,by linarith⟩
  refine ⟨x₀,hx0,hxc,?_⟩
  intro x hx
  apply he ?_ hx.2
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
  have hb : xCritical-δ/2 ≤ x₀ := le_max_right _ _
  linarith [hx.1]

end WP.V5.DenseGeometry.ExceptionalBridge
