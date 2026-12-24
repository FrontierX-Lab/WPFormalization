import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.CriticalRatios

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EndpointPower
open Set Filter Analysis WP.V5.Stage1.CuspEndpoint
open scoped Topology

theorem inverseY_tendsto_left :
    Tendsto inverseY (𝓝[<] xCritical) (𝓝[<] y₀) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨inverseY_tendsto_critical_left,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds]
    with x hxc hxp
  exact (inverseY_branch x ⟨hxp.le,hxc⟩).1.2

theorem rho_ratio_tendsto :
    Tendsto (fun x : ℝ => endpointRho x / Real.rpow (1-x/xCritical) (1/2 : ℝ))
      (𝓝[<] xCritical)
      (𝓝 (3 / Real.rpow ((criticalB/2)/xCritical) (1/2 : ℝ))) := by
  have ht := critical_root_cusp_ratio.comp inverseY_tendsto_left
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds]
    with x hxc hxp
  simp only [Function.comp_apply]
  rw [(inverseY_branch x ⟨hxp.le,hxc⟩).2]
  rfl

theorem Z_ratio_tendsto :
    Tendsto (fun x : ℝ => endpointZ x / Real.rpow (1-x/xCritical) (5/4 : ℝ))
      (𝓝[<] xCritical)
      (𝓝 (((2/15 : ℝ)*criticalB*Real.rpow 3 (3/2 : ℝ)) /
        Real.rpow ((criticalB/2)/xCritical) (5/4 : ℝ))) := by
  have ht := critical_action_cusp_ratio.comp inverseY_tendsto_left
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds]
    with x hxc hxp
  simp only [Function.comp_apply]
  rw [(inverseY_branch x ⟨hxp.le,hxc⟩).2]
  rfl

/-- Bounds for the actual root and normalized action, uniform before all
topology parameters. No endpoint value of the singular first-root data is used. -/
theorem power_bounds :
    ∃ K x₀ : ℝ, 1 ≤ K ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical,
        0 ≤ endpointRho x ∧ 0 ≤ endpointZ x ∧
        endpointRho x ≤ K * Real.rpow (1-x/xCritical) (1/2 : ℝ) ∧
        endpointZ x ≤ K * Real.rpow (1-x/xCritical) (5/4 : ℝ) := by
  let R : ℝ := 3 / Real.rpow ((criticalB/2)/xCritical) (1/2 : ℝ)
  let Z₀ : ℝ := ((2/15 : ℝ)*criticalB*Real.rpow 3 (3/2 : ℝ)) /
    Real.rpow ((criticalB/2)/xCritical) (5/4 : ℝ)
  have hk : 0 < (criticalB/2)/xCritical := by positivity [criticalB_pos,xCritical_pos_parameter]
  have hR : 0 < R := by dsimp [R]; positivity
  have hZ : 0 < Z₀ := by dsimp [Z₀]; positivity [criticalB_pos]
  let K : ℝ := max (2*R) (max (2*Z₀) 1)
  have hKR : 2*R ≤ K := le_max_left _ _
  have hKZ : 2*Z₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hr := rho_ratio_tendsto.eventually (Ioo_mem_nhds (half_lt_self hR)
    (show R < 2*R by linarith))
  have hz := Z_ratio_tendsto.eventually (Ioo_mem_nhds (half_lt_self hZ)
    (show Z₀ < 2*Z₀ by linarith))
  have he : ∀ᶠ x in 𝓝[<] xCritical,
      0 ≤ endpointRho x ∧ 0 ≤ endpointZ x ∧
        endpointRho x ≤ K * Real.rpow (1-x/xCritical) (1/2 : ℝ) ∧
        endpointZ x ≤ K * Real.rpow (1-x/xCritical) (5/4 : ℝ) := by
    filter_upwards [hr,hz,self_mem_nhdsWithin] with x hrx hzx hxc
    have hε : 0 < 1-x/xCritical :=
      sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hxc)
    have hρp := Real.rpow_pos_of_pos hε (1/2 : ℝ)
    have hZp := Real.rpow_pos_of_pos hε (5/4 : ℝ)
    refine ⟨?_,?_,?_,?_⟩
    · have h := (le_div_iff₀ hρp).mp
        (le_trans (half_pos hR).le hrx.1.le)
      simpa only [zero_mul] using h
    · have h := (le_div_iff₀ hZp).mp
        (le_trans (half_pos hZ).le hzx.1.le)
      simpa only [zero_mul] using h
    · exact ((div_le_iff₀ hρp).mp hrx.2.le).trans
        (mul_le_mul_of_nonneg_right hKR hρp.le)
    · exact ((div_le_iff₀ hZp).mp hzx.2.le).trans
        (mul_le_mul_of_nonneg_right hKZ hZp.le)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp he
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx₀ : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx₀c : x₀ < xCritical := max_lt_iff.mpr
    ⟨half_lt_self xCritical_pos_parameter,by linarith⟩
  refine ⟨K,x₀,hK,hx₀,hx₀c,?_⟩
  intro x hx
  apply he ?_ hx.2
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
  have hbound : xCritical-δ/2 ≤ x₀ := le_max_right _ _
  linarith [hx.1]

end WP.V5.DenseGeometry.EndpointPower
