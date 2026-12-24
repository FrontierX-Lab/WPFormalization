import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointBoundsProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointTilt

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set

/-- The complete original auxiliary endpoint head, including every tilt
in the original O(epsilon) window at the SAME physical radius. -/
theorem endpoint_auxiliary_bounds_proved :
    ∃ c C tilt x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < tilt ∧
      0 < x₀ ∧ x₀ < xCritical ∧ ∀ x ∈ Ioo x₀ xCritical,
      ∀ v ∈ Icc (0 : ℝ) (tilt*(1-x/xCritical)),
        x * Real.exp v < xCritical ∧ EndpointBounds c C (x * Real.exp v) := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hx₀c,hbounds⟩ := EndpointAux.plain_bounds
  refine ⟨c,C,1/2,x₀,hc,hC,by norm_num,hx₀,hx₀c,?_⟩
  intro x hx v hv
  have ht := EndpointAux.tilt_mem x₀ x v hx₀ hx hv
  exact ⟨ht.2,hbounds _ ht⟩

end WP.V5.DenseGeometry
