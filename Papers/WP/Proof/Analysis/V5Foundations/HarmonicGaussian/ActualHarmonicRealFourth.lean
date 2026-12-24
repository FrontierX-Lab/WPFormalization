import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.RealCosineFourth
/-! The real fourth-order cancellation for the actual harmonic characteristic
is proved from its actual probability weights and uniform fourth moment. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set MeasureTheory

lemma centeredHarmonic_cosine_hasSum (Y:ℝ) (hY:Y∈Icc 0 y₀) (t:ℝ) :
    HasSum (fun m:ℕ => harmonicMass Y m*Real.cos (((m:ℝ)-3/2)*t))
      (centeredHarmonic Y t).re := by
  have hs := (harmonicCharacteristic_hasSum Y hY t).mul_left
    (Complex.exp (-(3/2:ℂ)*(t:ℂ)*Complex.I))
  have he (m:ℕ) : Complex.exp (-(3/2:ℂ)*(t:ℂ)*Complex.I)*
      ((harmonicMass Y m:ℂ)*Complex.exp ((m:ℂ)*(t:ℂ)*Complex.I))=
        (harmonicMass Y m:ℂ)*Complex.exp ((((m:ℝ)-3/2)*t:ℝ)*Complex.I) := by
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [he] at hs
  have hr := Complex.hasSum_re hs
  change HasSum _ (centeredHarmonic Y t).re at hr
  convert hr using 1
  ext m
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_re]

lemma centeredHarmonic_real_quartic :
    ∃C:ℝ,0<C ∧ ∀Y∈Icc (0:ℝ) y₀,∀t:ℝ,
      |(centeredHarmonic Y t).re-(1-harmonicVariance Y/2*t^2)|≤C*|t|^4 := by
  obtain ⟨C,hC,hbound⟩ := harmonic_shifted_moments_uniform 4
  refine ⟨C,hC,?_⟩
  intro Y hY t
  have hs := ((centeredHarmonic_cosine_hasSum Y hY t).sub (harmonicMass_hasSum Y hY)).add
    ((harmonicVariance_summable Y hY).hasSum.mul_right (t^2/2))
  change HasSum (fun m:ℕ => harmonicMass Y m*Real.cos (((m:ℝ)-3/2)*t)-harmonicMass Y m+
    (((m:ℝ)-3/2)^2*harmonicMass Y m)*(t^2/2))
    ((centeredHarmonic Y t).re-1+harmonicVariance Y*(t^2/2)) at hs
  have hh := hs.norm_le_of_bounded ((hbound Y hY).1.hasSum.mul_right (|t|^4)) (fun m => by
    have hp := (harmonicMass_pos Y hY m).le
    have htrig := real_cosine_fourth_bound (((m:ℝ)-3/2)*t)
    have hshift : |(m:ℝ)-3/2|≤(m:ℝ)+2 := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hshift 4
    have hterm : harmonicMass Y m*Real.cos (((m:ℝ)-3/2)*t)-harmonicMass Y m+
        (((m:ℝ)-3/2)^2*harmonicMass Y m)*(t^2/2)=
          harmonicMass Y m*(Real.cos (((m:ℝ)-3/2)*t)-(1-(((m:ℝ)-3/2)*t)^2/2)) := by ring
    rw [hterm,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    calc
      _≤harmonicMass Y m*(|((m:ℝ)-3/2)*t|^4/6) := mul_le_mul_of_nonneg_left htrig hp
      _≤harmonicMass Y m*(|((m:ℝ)-3/2)*t|^4) := by nlinarith [mul_nonneg hp (pow_nonneg (abs_nonneg (((m:ℝ)-3/2)*t)) 4)]
      _≤harmonicMass Y m*(((m:ℝ)+2)^4*|t|^4) := by
        rw [abs_mul,mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) hp
      _=(((m:ℝ)+2)^4*harmonicMass Y m)*|t|^4 := by ring)
  rw [Real.norm_eq_abs] at hh
  have he : (centeredHarmonic Y t).re-1+harmonicVariance Y*(t^2/2)=
      (centeredHarmonic Y t).re-(1-harmonicVariance Y/2*t^2) := by ring
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hbound Y hY).2 (by positivity))

end WP.V5.FoundationsHarmonicGaussianProof
