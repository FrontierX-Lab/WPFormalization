import Papers.WP.Proof.Spectral.Huang.ModelCauchy.PositiveHalf

/-! Both original model poles are retained. The even physical convolution
combines them into the SAME actual F(delta)^j, with no factor-two loss. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier
open scoped _root_.Topology

lemma actual_positive_power_real_transform (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (delta : ℝ) :
    sourceMultiplierF b (delta : ℂ)^j =
      ∫ u : ℝ, (huangConvolutionTest b j u : ℂ)*
        Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ)) := by
  rw [sourceMultiplierF, ← actual_test_transform b j hj]
  unfold unscaledTransform
  congr 1
  funext u
  congr 1
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma actual_even_half_transform (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (delta : ℝ) :
    (∫ u : ℝ in Ioi 0, (huangConvolutionTest b j u : ℂ)*
      Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ))) +
    (∫ u : ℝ in Ioi 0, (huangConvolutionTest b j u : ℂ)*
      Complex.exp ((((1-delta)-1/2 : ℝ) : ℂ)*(u : ℂ))) =
      sourceMultiplierF b (delta : ℂ)^j := by
  obtain ⟨hc, hd⟩ := actual_convolution_test_smooth_compact b j hj
  obtain ⟨L, C, _hL, _hC, _ha, ht⟩ := actual_bump_tests b
  have heven := (ht j hj).2.2.2.1
  let f : ℝ → ℂ := fun u => (huangConvolutionTest b j u : ℂ)*
    Complex.exp (((delta-1/2 : ℝ) : ℂ)*(u : ℂ))
  let g : ℝ → ℂ := fun u => (huangConvolutionTest b j u : ℂ)*
    Complex.exp ((((1-delta)-1/2 : ℝ) : ℂ)*(u : ℂ))
  have hi : Integrable f :=
    ((Complex.continuous_ofReal.comp hd.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
      (hc.comp_left (by simp)).mul_right
  have hneg : (∫ u : ℝ in Iic 0, f u) = ∫ u : ℝ in Ioi 0, g u := by
    have hh := integral_comp_neg_Iic (0 : ℝ) g
    have he : (fun u : ℝ => g (-u)) = f := by
      funext u
      dsimp [g, f]
      rw [heven u]
      congr 1
      congr 1
      push_cast
      ring
    rw [he, neg_zero] at hh
    exact hh
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
  have hcomp : (Ioi (0 : ℝ))ᶜ=Iic 0 := compl_Ioi
  rw [hcomp, hneg] at hsplit
  rw [actual_positive_power_real_transform b j hj]
  exact hsplit

/-- Exact all-positive-power model identity, proved by two absolute Laplace
integrals plus the original even test, not a supplied residue formula. -/
theorem actual_two_pole_moment (b : HuangBump) (j : ℕ) (hj : 1 ≤ j)
    (sigma delta : ℝ) (hd : delta < sigma) (hd' : 1-delta < sigma) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      (((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ +
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(1-(delta : ℂ)))⁻¹)) ∧
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      (((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ +
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(1-(delta : ℂ)))⁻¹)) =
      sourceMultiplierF b (delta : ℂ)^j := by
  obtain ⟨hi, he⟩ := actual_positive_half_resolvent b j hj sigma delta hd
  obtain ⟨hi', he'⟩ := actual_positive_half_resolvent b j hj sigma (1-delta) hd'
  simp only [Complex.ofReal_sub, Complex.ofReal_one] at hi' he'
  have hh : (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      (((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ +
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(1-(delta : ℂ)))⁻¹)) =
      (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ +
       sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
        ((sigma : ℂ)-Complex.I*(r : ℂ)-(1-(delta : ℂ)))⁻¹) := by
    funext r; ring
  rw [hh]
  refine ⟨hi.add hi', ?_⟩
  rw [integral_add hi hi', mul_add, he, he']
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using actual_even_half_transform b j hj delta

end WP.V5.Spectral.ModelCauchy
