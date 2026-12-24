import Papers.WP.Proof.HigherOrder.V5SourceCentralIntegrals
import Papers.WP.Proof.Analysis.SourceScaledFourier
import Papers.WP.Proof.Analysis.FourierCentralModelTransfer

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set MeasureTheory WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_raw_contour_identity (M : ℂ → ℂ) (x σ T : ℝ) (k : ℕ) (Q : ℂ)
    (hMx : M x ≠ 0) :
    ((x:ℂ)⁻¹^k/(2*(Real.pi:ℂ)*(σ:ℂ))*(∫ t : ℝ in -T..T,
      Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
        M ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ)))))/Q =
      (M x/((x:ℂ)^k*(σ:ℂ)*Q))*((2*Real.pi:ℝ):ℂ)⁻¹*
        ∫ t : ℝ in -T..T, sourceCentered M x σ k ((t:ℂ)*Complex.I) := by
  have hi : (∫ t : ℝ in -T..T, sourceCentered M x σ k ((t:ℂ)*Complex.I)) =
      (M x)⁻¹*(∫ t : ℝ in -T..T,Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
        M ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ)))) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp only [sourceCentered]
    have he : -(k:ℂ)*((t:ℂ)*Complex.I)/(σ:ℂ) = -Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ) := by ring
    rw [he,mul_comm (t:ℂ) Complex.I]
    ring
  rw [hi]
  push_cast
  rw [inv_pow]
  field_simp

/-- Exact coefficient normalization and a single real base-factor error.
The eventual producer supplies actual pointwise, tail and prefactor bounds. -/
lemma source_central_coefficient_error (F M : ℂ → ℂ) (x R σ T : ℝ) (k : ℕ) (Q : ℂ)
    (hx : 0 < x) (hxR : x < R) (hσ : 0 < σ) (hT : 0 ≤ T)
    (hQ : Q ≠ 0) (hFx : F x ≠ 0) (hMx : M x ≠ 0)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (E RF A D δ : ℝ)
    (hM : IntegrableOn (fun t : ℝ => sourceCentered M x σ k ((t:ℂ)*Complex.I)) (Icc (-T) T))
    (hpoint : ∀ t ∈ Icc (-T) T,
      ‖scaledCenteredFourier (sourceCirclePGF F x) (k:ℝ) σ t-
        sourceCentered M x σ k ((t:ℂ)*Complex.I)‖ ≤ E)
    (htail : (∫ t : ℝ in (Icc (-T) T)ᶜ,
      ‖scaledCenteredFourier (sourceCirclePGF F x) (k:ℝ) σ t‖) ≤ RF)
    (hfull : (∫ t : ℝ, ‖scaledCenteredFourier (sourceCirclePGF F x) (k:ℝ) σ t‖) ≤ A)
    (hB : ‖M x/((x:ℂ)^k*(σ:ℂ)*Q)‖ ≤ D)
    (hAB : ‖F x/((x:ℂ)^k*(σ:ℂ)*Q)-M x/((x:ℂ)^k*(σ:ℂ)*Q)‖ ≤ δ) :
    ‖WP.coeff F k/Q-
      ((x:ℂ)⁻¹^k/(2*(Real.pi:ℂ)*(σ:ℂ))*(∫ t : ℝ in -T..T,
        Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
          M ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ)))))/Q‖ ≤
        (δ*A+D*(RF+2*T*E))/(2*Real.pi) := by
  let Fc := scaledCenteredFourier (sourceCirclePGF F x) (k:ℝ) σ
  let Mc := fun t : ℝ => sourceCentered M x σ k ((t:ℂ)*Complex.I)
  have hFi := scaledCenteredFourier_integrable (sourceCirclePGF F x)
    (sourceCirclePGF_sphere_continuous F x R hx hxR hF) (k:ℝ) σ
  have he := coefficient_prefactor_local_model_error Fc Mc
    (F x/((x:ℂ)^k*(σ:ℂ)*Q)) (M x/((x:ℂ)^k*(σ:ℂ)*Q)) T E RF A D δ hT hFi hM hpoint htail hfull hB hAB
  rw [source_coefficient_scaled_fourier F x R σ k Q hx hxR hσ hQ hFx hF,
    source_centered_raw_contour_identity M x σ T k Q hMx]
  have hIc : (∫ t : ℝ in -T..T, Mc t) = ∫ t : ℝ in Icc (-T) T, Mc t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T≤T),integral_Icc_eq_integral_Ioc]
  change ‖(F x/((x:ℂ)^k*(σ:ℂ)*Q))*((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,Fc t)-
      (M x/((x:ℂ)^k*(σ:ℂ)*Q))*((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ in -T..T,Mc t)‖ ≤ _
  rw [hIc]
  have hid : ∀ A B I J : ℂ, A*((2*Real.pi:ℝ):ℂ)⁻¹*I-B*((2*Real.pi:ℝ):ℂ)⁻¹*J=
      ((2*Real.pi:ℝ):ℂ)⁻¹*(A*I-B*J) := by intros;ring
  rw [hid,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0≤(2*Real.pi)⁻¹)).trans_eq (by ring)

end WP.HigherOrder.V5
