import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointLogDerivative

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EndpointAux
open Set Filter Analysis
open scoped Topology

/-- Both genuine endpoint scale estimates and both log derivatives, with
one pair of constants before every x in the full critical interval. -/
theorem plain_bounds :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, EndpointBounds c C x := by
  let R : ℝ := 3 / Real.rpow ((criticalB/2)/xCritical) (1/2 : ℝ)
  let Z₀ : ℝ := ((2/15 : ℝ)*criticalB*Real.rpow 3 (3/2 : ℝ)) /
    Real.rpow ((criticalB/2)/xCritical) (5/4 : ℝ)
  have hk : 0 < (criticalB/2)/xCritical := by positivity [criticalB_pos,xCritical_pos_parameter]
  have hR : 0 < R := by dsimp [R];positivity
  have hZ : 0 < Z₀ := by dsimp [Z₀];positivity [criticalB_pos]
  let c := min (R/2) (Z₀/2)
  let C := max (2*R) (max (2*Z₀) 7)
  have hc : 0 < c := lt_min (half_pos hR) (half_pos hZ)
  have hcR : c ≤ R/2 := min_le_left _ _
  have hcZ : c ≤ Z₀/2 := min_le_right _ _
  have hCR : 2*R ≤ C := le_max_left _ _
  have hCZ : 2*Z₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC7 : 7 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by linarith
  have hr := EndpointPower.rho_ratio_tendsto.eventually
    (Ioo_mem_nhds (half_lt_self hR) (show R < 2*R by linarith))
  have hz := EndpointPower.Z_ratio_tendsto.eventually
    (Ioo_mem_nhds (half_lt_self hZ) (show Z₀ < 2*Z₀ by linarith))
  have he : ∀ᶠ x in 𝓝[<] xCritical, EndpointBounds c C x := by
    filter_upwards [hr,hz,eventual_log_bound,self_mem_nhdsWithin] with x hrx hzx hlog hxc
    have hε : 0 < 1-x/xCritical :=
      sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hxc)
    have hρp := Real.rpow_pos_of_pos hε (1/2 : ℝ)
    have hZp := Real.rpow_pos_of_pos hε (5/4 : ℝ)
    dsimp only [EndpointBounds]
    refine ⟨?_,?_,?_,?_,?_⟩
    · have h := (mul_le_mul_of_nonneg_right hcR hρp.le).trans
        ((le_div_iff₀ hρp).mp hrx.1.le)
      simpa only [Real.sqrt_eq_rpow,Real.rpow_eq_pow] using h
    · have h := ((div_le_iff₀ hρp).mp hrx.2.le).trans
        (mul_le_mul_of_nonneg_right hCR hρp.le)
      simpa only [Real.sqrt_eq_rpow,Real.rpow_eq_pow] using h
    · exact (mul_le_mul_of_nonneg_right hcZ hZp.le).trans
        ((le_div_iff₀ hZp).mp hzx.1.le)
    · exact ((div_le_iff₀ hZp).mp hzx.2.le).trans
        (mul_le_mul_of_nonneg_right hCZ hZp.le)
    · exact hlog.trans (div_le_div_of_nonneg_right hC7 hε.le)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp he
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx₀ : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx₀c : x₀ < xCritical := max_lt_iff.mpr
    ⟨half_lt_self xCritical_pos_parameter,by linarith⟩
  refine ⟨c,C,x₀,hc,hC,hx₀,hx₀c,?_⟩
  intro x hx
  apply he ?_ hx.2
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
  have hbound : xCritical-δ/2 ≤ x₀ := le_max_right _ _
  linarith [hx.1]

end WP.V5.DenseGeometry.EndpointAux
