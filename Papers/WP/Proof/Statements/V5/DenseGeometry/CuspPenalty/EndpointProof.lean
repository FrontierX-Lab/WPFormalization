import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointPowerBounds
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointPowers

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set

/-- Complete original R.11, on the same actual endpoint functions and
uniformly in every source topology parameter. -/
theorem cusp_penalty_endpoint_proved :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, ∀ h v p_star r : ℕ,
      1 ≤ p_star → 2*v+p_star ≤ r →
      endpointZ x ^ (2*(h+v)+p_star-1) *
        Real.rpow (endpointRho x) (((p_star : ℝ)-1)/2) ≤
        C ^ (h+r) * Real.rpow (1-x/xCritical)
          ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+
            (3/2 : ℝ)*((p_star : ℝ)-1)) := by
  obtain ⟨K,x₀,hK,hx₀,hx₀c,hbounds⟩ := EndpointPower.power_bounds
  have hKp : 0 < K := (by norm_num : (0 : ℝ) < 1).trans_le hK
  refine ⟨K^2,x₀,pow_pos hKp _,hx₀,hx₀c,?_⟩
  intro x hx h v p r hp hr
  have hb := hbounds x hx
  have hε : 0 < 1-x/xCritical :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  exact EndpointPower.cancel K _ (endpointZ x) (endpointRho x) hK hε
    hb.2.1 hb.1 hb.2.2.2 hb.2.2.1 h v p r hp hr

end WP.V5.DenseGeometry
