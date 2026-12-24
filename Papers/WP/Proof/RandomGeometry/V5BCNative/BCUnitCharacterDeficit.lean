import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Norm

/-! Two atoms give a quantitative lower bound on the variance of a
unit-valued lattice phase. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.BC

/-- The variance of a measurable unit-valued phase is the deficit of the
squared norm of its mean. -/
theorem unitCharacter_deficit {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (z : A → ℂ) (hz : Measurable z) (hUnit : ∀ x, ‖z x‖ = 1) :
    let F := ∫ x, z x ∂μ
    (∫ x, ‖z x - F‖^2 ∂μ) = 1 - ‖F‖^2 := by
  intro F
  let w (x : A) := z x * (starRingEnd ℂ) F
  have hInt : Integrable w μ :=
    Integrable.of_bound (hz.mul measurable_const).aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun x => by simp [w, hUnit])
  have hIntRe : Integrable (fun x => (w x).re) μ := hInt.re
  have hMean : (∫ x, (w x).re ∂μ) = ‖F‖^2 := by
    have hRe : (∫ x, (w x).re ∂μ) = (∫ x, w x ∂μ).re := integral_re hInt
    rw [hRe]
    change (∫ x, z x * (starRingEnd ℂ) F ∂μ).re = _
    rw [integral_mul_const]
    change (F * (starRingEnd ℂ) F).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hPoint (x : A) : ‖z x - F‖^2 = 1 + ‖F‖^2 - 2 * (w x).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (z x),
      ← Complex.sq_norm F, hUnit x, one_pow]
  simp_rw [hPoint]
  rw [integral_sub (integrable_const _) (hIntRe.const_mul 2), integral_const,
    integral_const_mul, hMean, probReal_univ, one_smul]
  ring

/-- For any two atoms of a unit phase, their separation gives a lower
bound on the mean phase's squared-norm deficit. -/
theorem unitCharacter_two_atom_deficit {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]
    (z : A → ℂ) (hz : Measurable z) (hUnit : ∀ x, ‖z x‖ = 1)
    (u v : A) (e : ℝ) (hE : 0 ≤ e) (hu : e ≤ μ.real {u}) (hv : e ≤ μ.real {v}) :
    e * ‖z u - z v‖^2 ≤ 4 * (1 - ‖∫ x, z x ∂μ‖^2) := by
  let F := ∫ x, z x ∂μ
  let f (x : A) : ℝ := ‖z x - F‖^2
  have hInt : Integrable f μ := by
    have hMeas : Measurable f := (hz.sub measurable_const).norm.pow_const _
    refine Integrable.of_bound hMeas.aestronglyMeasurable ((1 + ‖F‖)^2) ?_
    apply Filter.Eventually.of_forall
    intro x
    have h := norm_sub_le (z x) F
    rw [hUnit x] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  have hLower (a : A) : μ.real {a} * f a ≤ ∫ x, f x ∂μ := by
    have h : (∫ x in {a}, f x ∂μ) ≤ ∫ x, f x ∂μ :=
      setIntegral_le_integral hInt (Filter.Eventually.of_forall fun x => sq_nonneg _)
    rwa [integral_singleton, smul_eq_mul] at h
  have h1 := (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans (hLower u)
  have h2 := (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans (hLower v)
  have hNorm : ‖z u - z v‖ ≤ ‖z u - F‖ + ‖z v - F‖ := by
    rw [show z u - z v = (z u - F) - (z v - F) by ring]
    exact norm_sub_le _ _
  have hSq : ‖z u - z v‖^2 ≤ 2 * (f u + f v) := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hNorm
    unfold f
    nlinarith [sq_nonneg (‖z u - F‖ - ‖z v - F‖)]
  have hDeficit : (∫ x, f x ∂μ) = 1 - ‖F‖^2 := unitCharacter_deficit μ z hz hUnit
  change e * ‖z u - z v‖^2 ≤ _
  calc
    _ ≤ e * (2 * (f u + f v)) := mul_le_mul_of_nonneg_left hSq hE
    _ ≤ 4 * (1 - ‖F‖^2) := by linarith

end WP.V5.Brownian.BC
