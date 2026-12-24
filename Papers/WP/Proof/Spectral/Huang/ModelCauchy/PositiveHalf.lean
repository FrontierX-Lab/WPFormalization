import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Resolvent

/-! Genuine two-variable absolute Fourier--Laplace interchange, for every
positive convolution power and an actual fixed pole delta<sigma. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier
open scoped _root_.Topology

def poleKernel (b : HuangBump) (j : ℕ) (sigma delta : ℝ) (p : ℝ × ℝ) : ℂ :=
  sourceMultiplierF b ((sigma : ℂ)-Complex.I*(p.1 : ℂ))^j *
    (Complex.exp (((delta-sigma : ℝ) : ℂ)*(p.2 : ℂ)) *
      Complex.exp (Complex.I*(p.1 : ℂ)*(p.2 : ℂ)))

lemma pole_kernel_norm (b : HuangBump) (j : ℕ) (sigma delta : ℝ) (p : ℝ × ℝ) :
    ‖poleKernel b j sigma delta p‖ =
      ‖sourceMultiplierF b ((sigma : ℂ)-Complex.I*(p.1 : ℂ))^j‖ *
        Real.exp ((delta-sigma)*p.2) := by
  rw [poleKernel, norm_mul, resolvent_exponential_norm]

lemma pole_kernel_integrable (b : HuangBump) (j : ℕ) (hj : 1 ≤ j)
    (sigma delta : ℝ) (hd : delta < sigma) :
    Integrable (poleKernel b j sigma delta) (volume.prod (volume.restrict (Ioi 0))) := by
  have hf := (source_positive_power_shifted_inversion b j hj sigma 0).1
  have he := integrableOn_exp_mul_Ioi (sub_neg.mpr hd) 0
  have hm : AEStronglyMeasurable (poleKernel b j sigma delta)
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hk : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (((delta-sigma : ℝ) : ℂ)*(p.2 : ℂ)) *
          Complex.exp (Complex.I*(p.1 : ℂ)*(p.2 : ℂ))) := by fun_prop
    exact hf.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable
  apply (hf.norm.mul_prod he).mono' hm
  exact Eventually.of_forall (fun p => (pole_kernel_norm b j sigma delta p).le)

lemma pole_kernel_integral_right (b : HuangBump) (j : ℕ) (sigma delta r : ℝ)
    (hd : delta < sigma) :
    (∫ u : ℝ in Ioi 0, poleKernel b j sigma delta (r,u)) =
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ := by
  dsimp only [poleKernel]
  rw [integral_const_mul, resolvent_exponential_integral sigma delta r hd]

lemma pole_kernel_integral_left (b : HuangBump) (j : ℕ) (hj : 1 ≤ j)
    (sigma delta u : ℝ) :
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ, poleKernel b j sigma delta (r,u)) =
      (huangConvolutionTest b j u : ℂ)*Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ)) := by
  have hphase (r : ℝ) : poleKernel b j sigma delta (r,u) =
      Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ)) *
        (sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
          Complex.exp (Complex.I*(r : ℂ)*(u : ℂ)-((sigma-1/2 : ℝ) : ℂ)*(u : ℂ))) := by
    dsimp only [poleKernel]
    have he : Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
        Complex.exp (Complex.I*(r : ℂ)*(u : ℂ)) =
        Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ)) *
        Complex.exp (Complex.I*(r : ℂ)*(u : ℂ)-((sigma-1/2 : ℝ) : ℂ)*(u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  simp_rw [hphase]
  rw [integral_const_mul]
  have hh := (source_positive_power_shifted_inversion b j hj sigma u).2
  rw [hh]
  ring

/-- No conditional contour identity: the original positive-half test
pairing is genuinely the fixed-pole vertical integral. -/
theorem actual_positive_half_resolvent (b : HuangBump) (j : ℕ) (hj : 1 ≤ j)
    (sigma delta : ℝ) (hd : delta < sigma) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹) ∧
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹) =
      ∫ u : ℝ in Ioi 0, (huangConvolutionTest b j u : ℂ)*
        Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ)) := by
  have hi := pole_kernel_integrable b j hj sigma delta hd
  have hswap := integral_integral_swap
    (f := fun (r u : ℝ) => poleKernel b j sigma delta (r,u)) hi
  have hprod := hi.integral_prod_left
  simp_rw [pole_kernel_integral_right b j sigma delta _ hd] at hprod hswap
  refine ⟨hprod, ?_⟩
  rw [hswap, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  exact pole_kernel_integral_left b j hj sigma delta u

end WP.V5.Spectral.ModelCauchy
