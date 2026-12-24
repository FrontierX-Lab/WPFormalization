import Papers.WP.Proof.HigherOrder.V5SwitchingResidualAbsorption
import Papers.WP.Proof.HigherOrder.V5GaussianCommonConstants

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5

lemma switching_error_budget (err C0 B0 E Cf Bf h a : ℝ) (N : ℕ)
    (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hE : 0 ≤ E) (hCf : 0 ≤ Cf)
    (hConstants : C0+E ≤ Cf) (hBase : B0 ≤ Bf) (hh : 0 < h)
    (hError : err ≤ C0*B0^N*(N.factorial:ℝ)/h^N+E*Real.exp (-a*h))
    (hExp : Real.exp (-a*h) ≤ Bf^N*(N.factorial:ℝ)/h^N) :
    err ≤ Cf*Bf^N*(N.factorial:ℝ)/h^N := by
  have ht := gaussian_factorial_majorant_mono C0 B0 C0 Bf h N hB0 hC0 le_rfl hBase hh
  calc
    _ ≤ C0*B0^N*(N.factorial:ℝ)/h^N+E*Real.exp (-a*h) := hError
    _ ≤ C0*Bf^N*(N.factorial:ℝ)/h^N+E*(Bf^N*(N.factorial:ℝ)/h^N) :=
      add_le_add ht (mul_le_mul_of_nonneg_left hExp hE)
    _ = (C0+E)*Bf^N*(N.factorial:ℝ)/h^N := by ring
    _ ≤ Cf*Bf^N*(N.factorial:ℝ)/h^N := by
      have hBf : 0 ≤ Bf := hB0.trans hBase
      exact gaussian_factorial_majorant_mono (C0+E) Bf Cf Bf h N hBf hCf hConstants le_rfl hh

end WP.HigherOrder.V5
