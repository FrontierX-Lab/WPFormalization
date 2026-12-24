import Papers.WP.Proof.Coefficients.V5TriangularUniform.ScaledError

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

def scaledProbabilityKernel (p : PMF ℕ) (h m : ℕ) (t : ℝ) : ℂ :=
  if |t/fluctuationScale p h|≤Real.pi then
    Complex.exp (-(Complex.I*(t/fluctuationScale p h)*m))*
      (lawCharacteristic p (t/fluctuationScale p h))^h else 0

lemma negative_phase_norm (m : ℕ) (θ : ℝ) : ‖Complex.exp (-(Complex.I*θ*m))‖=1 := by
  rw [Complex.exp_neg,norm_inv,phase_norm,inv_one]

lemma scaledProbabilityKernel_measurable (p : PMF ℕ) (h m : ℕ) : Measurable (scaledProbabilityKernel p h m) := by
  have hraw : Continuous (fun t : ℝ => Complex.exp (-(Complex.I*(t/fluctuationScale p h)*m))*
      (lawCharacteristic p (t/fluctuationScale p h))^h) := by
    have hc := characteristic_continuous p
    fun_prop
  change Measurable ({t : ℝ | |t/fluctuationScale p h|≤Real.pi}.indicator
    (fun t : ℝ => Complex.exp (-(Complex.I*(t/fluctuationScale p h)*m))*
      (lawCharacteristic p (t/fluctuationScale p h))^h))
  exact hraw.measurable.indicator ((isClosed_le (by fun_prop) continuous_const).measurableSet)

lemma scaledProbabilityKernel_gaussian_bound (p : PMF ℕ) (h m : ℕ) (z c C : ℝ)
    (hh : 1≤h) (hc : 0<c) (hC : 0<C) (hsource : TriangularHypotheses p z c C) (t : ℝ) :
    ‖scaledProbabilityKernel p h m t‖≤Real.exp (-(2*c/(Real.pi^2*C))*t^2) := by
  unfold scaledProbabilityKernel
  split_ifs with ht
  · rw [←Complex.ofReal_div,norm_mul,norm_pow,negative_phase_norm,one_mul]
    exact scaled_characteristic_gaussian_bound p h z c C hh hsource.1 hc hC hsource.2.2.1
      hsource.2.2.2.1 hsource.2.1 t ht
  · simp only [norm_zero]
    positivity

lemma array_fluctuationScale_tendsto (ps : ℕ→PMF ℕ) (hs : ℕ→ℕ) (zs : ℕ→ℝ) (c C : ℝ)
    (hc : 0<c) (hsource : ∀ j : ℕ,TriangularHypotheses (ps j) (zs j) c C)
    (hscale : Tendsto (fun j : ℕ => (hs j:ℝ)*zs j) atTop atTop) :
    Tendsto (fun j : ℕ => fluctuationScale (ps j) (hs j)) atTop atTop := by
  have hlow (j : ℕ) : c*((hs j:ℝ)*zs j)≤(hs j:ℝ)*lawVariance (ps j) := by
    have hh := mul_le_mul_of_nonneg_left (source_variance_bounds (ps j) (zs j) c C (hsource j)).1
      (Nat.cast_nonneg (α:=ℝ) (hs j))
    nlinarith only [hh]
  have hv : Tendsto (fun j : ℕ => (hs j:ℝ)*lawVariance (ps j)) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall hlow) (hscale.const_mul_atTop hc)
  exact Real.tendsto_sqrt_atTop.comp hv

end WP.V5.CoefficientsVolume.TriangularUniform
