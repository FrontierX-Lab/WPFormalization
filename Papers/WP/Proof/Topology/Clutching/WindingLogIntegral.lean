import Papers.WP.Proof.Topology.Clutching.IntegralLogPrimitive
import Papers.WP.Proof.Topology.Clutching.NormalizedComplexPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The logarithmic integral of an actual nonzero closed complex path equals
its original signed covering winding, with parameter interval exactly [0,1]. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Analysis.WindingLogIntegral
open Set Topology WP.CircleLift MeasureTheory
open scoped unitInterval ContDiff

variable {h h' : ℝ → ℂ}

/-- The original real covering lift is the imaginary part of the constructed
actual integral primitive; the identity uses covering-lift uniqueness. -/
theorem angleLift_eq_logPrimitive_im
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t) (he : h 1 = h 0) :
    (angleLift (normalizedComplexPath h hc hn he) : I → ℝ) =
      fun t : I => (logPrimitive h h' t).im := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
  refine ⟨Complex.continuous_im.comp (logPrimitive_continuousOn hc hc' hn).domRestrict, ?_, ?_⟩
  · funext t
    change Circle.exp (logPrimitive h h' t).im = normalizedComplexPath h hc hn he t
    rw [← phase_exp]
    have hexp := exp_logPrimitive hc hc' hn hd t t.property
    apply Circle.ext
    rw [normalizedComplexPath_phase_div]
    simp only [phase_coe, hexp]
  · simp

/-- Complete logarithmic integral formula for an arbitrary nonzero base value.
The assumptions are ordinary C1 path data on the closed interval: continuity
of h and its continuous derivative, with the derivative law on the interior. -/
theorem integral_logDerivative_eq_winding
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t) (he : h 1 = h 0) :
    (∫ t in (0 : ℝ)..1, h' t / h t) =
      (winding (normalizedComplexPath h hc hn he) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hexp : Complex.exp (logPrimitive h h' 1) = 1 := by
    rw [exp_logPrimitive hc hc' hn hd 1 (by simp), he,
      div_self (hn 0 (by simp))]
  obtain ⟨n, hnF⟩ := Complex.exp_eq_one_iff.mp hexp
  have hw : winding (normalizedComplexPath h hc hn he) = n := by
    apply winding_eq_of_endpoint
    rw [angleLift_eq_logPrimitive_im hc hc' hn hd he]
    change (logPrimitive h h' 1).im = (n : ℝ) * (2 * Real.pi)
    rw [hnF]
    simp
  change logPrimitive h h' 1 = _
  rw [hw]
  exact hnF

/-- The conventional complex factor 1/(2πi), with the same signed winding. -/
theorem normalized_integral_logDerivative
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t) (he : h 1 = h 0) :
    (1 / (2 * Real.pi * Complex.I)) * (∫ t in (0 : ℝ)..1, h' t / h t) =
      (winding (normalizedComplexPath h hc hn he) : ℂ) := by
  rw [integral_logDerivative_eq_winding hc hc' hn hd he]
  have hnpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp

/-- In particular the integrand is the actual derivative of any genuine C1
complex loop; no derivative or lift is supplied as an independent interface. -/
theorem integral_deriv_div_eq_winding (h : ℝ → ℂ) (hc : ContDiff ℝ 1 h)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) :
    (∫ t in (0 : ℝ)..1, deriv h t / h t) =
      (winding (normalizedComplexPath h hc.continuous.continuousOn hn he) : ℂ) *
        (2 * Real.pi * Complex.I) :=
  integral_logDerivative_eq_winding hc.continuous.continuousOn
    hc.continuous_deriv_one.continuousOn hn (fun t _ => (hc.differentiable (by simp) t).hasDerivAt) he

theorem normalized_integral_deriv_div (h : ℝ → ℂ) (hc : ContDiff ℝ 1 h)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) :
    (1 / (2 * Real.pi * Complex.I)) * (∫ t in (0 : ℝ)..1, deriv h t / h t) =
      (winding (normalizedComplexPath h hc.continuous.continuousOn hn he) : ℂ) :=
  normalized_integral_logDerivative hc.continuous.continuousOn
    hc.continuous_deriv_one.continuousOn hn (fun t _ => (hc.differentiable (by simp) t).hasDerivAt) he

end WP.Analysis.WindingLogIntegral
