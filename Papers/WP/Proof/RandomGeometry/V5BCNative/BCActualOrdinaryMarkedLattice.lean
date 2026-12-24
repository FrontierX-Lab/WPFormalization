import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedSupport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two-dimensional lattice period of the true marked offspring law.
Three positive original chart atoms rule out all other unit frequencies. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem ae_eq_integral_of_unit_norm {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (z : A → ℂ) (hz : Measurable z) (hUnit : ∀ x, ‖z x‖ = 1)
    (hIntegral : ‖∫ x, z x ∂μ‖ = 1) : z =ᵐ[μ] fun _ => ∫ x, z x ∂μ := by
  let F := ∫ x, z x ∂μ
  have hF : ‖F‖ = 1 := hIntegral
  let w (x : A) := z x * star F
  have hw : Measurable w := hz.mul measurable_const
  have hW (x : A) : ‖w x‖ = 1 := by simp [w, hUnit, hF]
  have hInt : Integrable w μ :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => (hW x).le)
  have hIntRe : Integrable (fun x => (w x).re) μ := hInt.re
  have hReal : (∫ x, (w x).re ∂μ) = 1 := by
    have hRe : (∫ x, (w x).re ∂μ) = (∫ x, w x ∂μ).re := integral_re hInt
    rw [hRe]
    change (∫ x, z x * star F ∂μ).re = 1
    rw [integral_mul_const]
    change (F * (starRingEnd ℂ) F).re = 1
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, hF, one_pow]
  have hBound (x : A) : (w x).re ≤ 1 := (Complex.re_le_norm _).trans_eq (hW x)
  have hDefect : Integrable (fun x => 1 - (w x).re) μ := (integrable_const 1).sub hIntRe
  have hZero : (∫ x, 1 - (w x).re ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hIntRe, integral_const, hReal, probReal_univ]
    simp
  have hAe := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hBound x)) hDefect).mp hZero
  filter_upwards [hAe] with x hx
  have hre : (w x).re = 1 := (sub_eq_zero.mp hx).symm
  have hnorm := Complex.sq_norm (w x)
  rw [hW x, Complex.normSq_apply, hre] at hnorm
  have him : (w x).im ^ 2 = 0 := by nlinarith
  have hEq : w x = 1 := by
    apply Complex.ext
    · exact hre
    · exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp him
  have hConj : F * star F = 1 := by
    change F * (starRingEnd ℂ) F = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hF, one_pow, Complex.ofReal_one]
  have hNe : star F ≠ 0 := by
    intro h
    have hh := hConj
    rw [h, mul_zero] at hh
    exact zero_ne_one hh
  exact mul_right_cancel₀ hNe (hEq.trans hConj.symm)

private theorem exp_I_eq_one_on_window {t : ℝ} (ht : |t| ≤ Real.pi)
    (h : Complex.exp ((t : ℂ) * Complex.I) = 1) : t = 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hEq : t = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hp := Real.pi_pos
  have hLow : -(1 : ℝ) < (k : ℝ) := by
    by_contra! h'
    have h' := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  have hHigh : (k : ℝ) < 1 := by
    by_contra! h'
    have h' := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  have hl' : -1 < k := by exact_mod_cast hLow
  have hu' : k < 1 := by exact_mod_cast hHigh
  have hInt : k = 0 := by omega
  simpa [hInt] using hEq

/-- The actual joint lattice character has modulus strictly below one at
every nonzero frequency in the fundamental square. -/
theorem actualBCMarkedOffspring_characteristic_norm_lt_one {t u : ℝ}
    (ht : |t| ≤ Real.pi) (hu : |u| ≤ Real.pi) (hNonzero : t ≠ 0 ∨ u ≠ 0) :
    ‖actualBCMarkedOffspringCharacteristic (t, u)‖ < 1 := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let z (m : ℕ × ℕ) := integerPairBridgePhase (actualBCMarkedOffspringStep m) (t, u)
  let F : ℂ := ∫ m, z m ∂μ
  change ‖F‖ < 1
  have hUnit (m : ℕ × ℕ) : ‖z m‖ = 1 := norm_integerPairBridgePhase _ _
  have hBound : ‖F‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun m => (hUnit m).le)
    simpa only [probReal_univ, one_mul] using h
  by_contra! hGe
  have hAe : z =ᵐ[μ] fun _ => F := ae_eq_integral_of_unit_norm μ z
    (measurable_of_countable _) hUnit (le_antisymm hBound hGe)
  have hAt (k e : ℕ) (hp : 0 < ordinaryMarkedOffspringWeight (k, e)) : z (k, e) = F := by
    by_contra hNe
    have hSub : ({(k, e)} : Set (ℕ × ℕ)) ⊆ {m | ¬ z m = F} := singleton_subset_iff.mpr hNe
    have hZero := measure_mono_null hSub (ae_iff.mp hAe)
    change actualBCMarkedOffspring {(k, e)} = 0 at hZero
    rw [actualBCMarkedOffspring_atom] at hZero
    exact hp.ne' hZero
  have h0 : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.exp ((u : ℂ) * Complex.I) = F := by
    simpa [z, actualBCMarkedOffspringStep, integerPairBridgePhase, integerBridgePhase] using
      hAt 0 1 ordinaryMarkedOffspringWeight_zero_one_pos
  have h1 : Complex.exp ((u : ℂ) * Complex.I) = F := by
    simpa [z, actualBCMarkedOffspringStep, integerPairBridgePhase, integerBridgePhase] using
      hAt 1 1 ordinaryMarkedOffspringWeight_one_one_pos
  have h2 : Complex.exp ((t : ℂ) * Complex.I) = F := by
    have h := hAt 2 0 ordinaryMarkedOffspringWeight_two_zero_pos
    norm_num [z, actualBCMarkedOffspringStep, integerPairBridgePhase, integerBridgePhase] at h
    exact h
  have hT' : Complex.exp (-((t : ℂ) * Complex.I)) = 1 := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((u : ℂ) * Complex.I))
    rw [h0, one_mul, h1]
  have hT : Complex.exp ((t : ℂ) * Complex.I) = 1 := by simpa [Complex.exp_neg] using hT'
  have hU : Complex.exp ((u : ℂ) * Complex.I) = 1 := h1.trans (h2.symm.trans hT)
  exact hNonzero.elim (fun hn => hn (exp_I_eq_one_on_window ht hT))
    (fun hn => hn (exp_I_eq_one_on_window hu hU))

end WP.V5.Brownian.BC.OrdinaryOffspring
