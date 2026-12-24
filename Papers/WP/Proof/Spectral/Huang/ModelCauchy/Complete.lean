import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Integration

/-! The EXACT original model contribution, not merely a fixed-pole helper:
all original waists0<s<=S and the whole original vertical line. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelZeta ZetaSplit
open FunnelLaplace
open scoped _root_.Topology

/-- Original eq:critical-model-cauchy. The proof is an equivalent OWN
Fourier--Laplace/Fubini argument with both model poles, rather than an
assumed residue formula. It retains exact x_s=F(delta(s)) and w(s). -/
theorem source_actual_model_cauchy (b : HuangBump) (sigma v S : ℝ)
    (hsigma : 1 < sigma) (_hS : 0 < S)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
      ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
        modelIntegral S ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
    IntegrableOn (fun s : ℝ => (waistWeight s : ℂ) *
      (sourceMultiplierF b (modelExponent s : ℂ)/
        ((v : ℂ)-sourceMultiplierF b (modelExponent s : ℂ)))) (Ioc 0 S) ∧
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
        ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
          modelIntegral S ((sigma : ℂ)-Complex.I*(r : ℂ))) =
      ∫ s : ℝ in Ioc 0 S, (waistWeight s : ℂ) *
        (sourceMultiplierF b (modelExponent s : ℂ)/
          ((v : ℂ)-sourceMultiplierF b (modelExponent s : ℂ))) := by
  have hi := model_contour_kernel_integrable b sigma v S hsigma hv
  have hswap := integral_integral_swap
    (f := fun (r s : ℝ) => modelContourKernel b sigma v (r,s)) hi
  have hright := hi.integral_prod_left
  have hleft := (hi.integral_prod_right).const_mul (((1/(2*Real.pi) : ℝ) : ℂ))
  simp_rw [model_contour_integral_right b sigma v S _ hsigma] at hswap hright
  refine ⟨hright, hleft.congr (Eventually.of_forall (fun s => model_contour_integral_left b sigma v s hsigma hv)), ?_⟩
  rw [hswap, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => model_contour_integral_left b sigma v s hsigma hv)

end WP.V5.Spectral.ModelCauchy
