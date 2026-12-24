import Papers.WP.Proof.Spectral.Huang.ModelCauchy.EvenPair
import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Source

/-! Evaluation of the complete geometric-resolvent model at EVERY fixed
original exponent, with the exact positive-power / orientation factors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent
open scoped _root_.Topology

def twoPole (delta : ℝ) (z : ℂ) : ℂ := (z-(delta : ℂ))⁻¹+(z-(1-(delta : ℂ)))⁻¹

lemma source_multiplier_monotone (b : HuangBump) (delta sigma : ℝ)
    (hd : 1/2 ≤ delta) (hds : delta ≤ sigma) :
    (sourceMultiplierF b (delta : ℂ)).re ≤ (sourceMultiplierF b (sigma : ℂ)).re := by
  rw [actual_source_multiplier_real_cosh, actual_source_multiplier_real_cosh]
  have hi (s : ℝ) : Integrable (fun u : ℝ => huangBumpConvolution b u*Real.cosh ((s-1/2)*u)) :=
    ((bump_convolution_continuous b).mul (by fun_prop)).integrable_of_hasCompactSupport
      (bump_convolution_compact b).mul_right
  apply integral_mono (hi delta) (hi sigma)
  intro u
  apply mul_le_mul_of_nonneg_left _ (bump_convolution_nonneg b u)
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ delta-1/2),
    abs_of_nonneg (by linarith : 0 ≤ sigma-1/2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)

lemma one_pole_vertical_bound (sigma delta r : ℝ) (hs : 1 < sigma) (hd : delta ≤ 1) :
    ‖((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹‖ ≤ 1/(sigma-1) := by
  have hn : sigma-1 ≤ ‖(sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ)‖ := by
    have hh := Complex.re_le_norm ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hh
    linarith
  rw [norm_inv, ← one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hs) hn

lemma two_pole_vertical_bound (sigma delta r : ℝ) (hs : 1 < sigma)
    (hd : delta ∈ Icc (1/2 : ℝ) 1) :
    ‖twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))‖ ≤ 2/(sigma-1) := by
  have h1 := one_pole_vertical_bound sigma delta r hs hd.2
  have h2 := one_pole_vertical_bound sigma (1-delta) r hs (by linarith [hd.1])
  rw [Complex.ofReal_sub, Complex.ofReal_one] at h2
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1/(sigma-1)+1/(sigma-1) := add_le_add h1 h2
    _ = _ := by ring

lemma two_pole_vertical_continuous (sigma delta : ℝ) (hs : 1 < sigma)
    (hd : delta ∈ Icc (1/2 : ℝ) 1) :
    Continuous (fun r : ℝ => twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))) := by
  have hn (d : ℝ) (hd : d ≤ 1) (r : ℝ) :
      (sigma : ℂ)-Complex.I*(r : ℂ)-(d : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hh
    linarith
  have h1 : Continuous (fun r : ℝ => ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹) :=
    (by fun_prop : Continuous (fun r : ℝ => (sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))).inv₀ (hn delta hd.2)
  have h2 : Continuous (fun r : ℝ => ((sigma : ℂ)-Complex.I*(r : ℂ)-((1-delta : ℝ) : ℂ))⁻¹) :=
    (by fun_prop : Continuous (fun r : ℝ => (sigma : ℂ)-Complex.I*(r : ℂ)-((1-delta : ℝ) : ℂ))).inv₀
      (hn (1-delta) (by linarith [hd.1]))
  simpa only [twoPole, Complex.ofReal_sub, Complex.ofReal_one, Pi.add_apply] using h1.fun_add h2

/-- Exact fixed-model formula. Both poles, ALL positive powers and the
original factor 1/(2pi) are derived, not assumed as a residue identity. -/
theorem actual_fixed_model_cauchy (b : HuangBump) (sigma delta v : ℝ)
    (hs : 1 < sigma) (hd : delta ∈ Icc (1/2 : ℝ) 1)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
      ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
        twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
        ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
          twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))) =
      sourceMultiplierF b (delta : ℂ)/((v : ℂ)-sourceMultiplierF b (delta : ℂ)) := by
  obtain ⟨hM, _hreal, hFint, hFb⟩ := actual_source_multiplier_vertical_bound b sigma
  obtain ⟨hint, hsum⟩ := geometric_integral_hasSum
    (fun r => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)))
    (fun r => twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ)))
    ((sourceMultiplierF b (sigma : ℂ)).re) (2/(sigma-1)) v hM
    (by positivity) hv hFint (two_pole_vertical_continuous sigma delta hs hd).aestronglyMeasurable hFb
    (fun r => two_pole_vertical_bound sigma delta r hs hd)
  refine ⟨hint, ?_⟩
  have hh := hsum.mul_left (((1/(2*Real.pi) : ℝ) : ℂ))
  have hcoeff (n : ℕ) : ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^(n+1) *
        twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))/(v : ℂ)^(n+1)) =
      sourceMultiplierF b (delta : ℂ)^(n+1)/(v : ℂ)^(n+1) := by
    have he := (actual_two_pole_moment b (n+1) (by omega) sigma delta
      (lt_of_le_of_lt hd.2 hs) (by linarith [hd.1])).2
    change ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^(n+1) *
        twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ))) =
      sourceMultiplierF b (delta : ℂ)^(n+1) at he
    calc
      _ = (((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
        sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^(n+1) *
          twoPole delta ((sigma : ℂ)-Complex.I*(r : ℂ)))) / (v : ℂ)^(n+1) := by
        simp only [div_eq_mul_inv]
        rw [integral_mul_const]
        ring
      _ = _ := congrArg (fun z : ℂ => z/(v : ℂ)^(n+1)) he
  simp_rw [hcoeff] at hh
  obtain ⟨hMd, hdreal, _hid, _hbd⟩ := actual_source_multiplier_vertical_bound b delta
  have hv0 : 0 < v := lt_of_le_of_lt hM hv
  have hnorm : ‖sourceMultiplierF b (delta : ℂ)‖ < v := by
    rw [hdreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMd]
    exact (source_multiplier_monotone b delta sigma hd.1 (by linarith [hd.2])).trans_lt hv
  have hg := geometric_complex_hasSum (sourceMultiplierF b (delta : ℂ)) 1 v hv0 hnorm
  simp only [mul_one] at hg
  exact hh.unique hg

end WP.V5.Spectral.ModelCauchy
