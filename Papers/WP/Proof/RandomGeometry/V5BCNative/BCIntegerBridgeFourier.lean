import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The integer-frequency inversion used for the ordinary conditioned
Budd–Curien walk. The phase is the original `2π`-periodic lattice phase. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval BigOperators

namespace WP.V5.Brownian.BC

/-- The Fourier character for the integer displacement `m`. -/
def integerBridgePhase (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((m : ℂ) * t * Complex.I)

@[simp] theorem norm_integerBridgePhase (m : ℤ) (t : ℝ) : ‖integerBridgePhase m t‖ = 1 := by
  simp [integerBridgePhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The exact integer orthogonality on the interval of length `2π`. -/
theorem integral_integerBridgePhase (m : ℤ) :
    (∫ t in -Real.pi..Real.pi, integerBridgePhase m t) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases h : m = 0
  · subst m
    simp [integerBridgePhase, intervalIntegral.integral_const]
    ring
  · let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero
    have hPeriod : Complex.exp (c * Real.pi) = Complex.exp (c * (-Real.pi : ℝ)) := by
      have he : c * (Real.pi : ℂ) = c * (-Real.pi : ℝ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [Complex.ofReal_neg]
        dsimp [c]
        ring
      rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hPhase (t : ℝ) : integerBridgePhase m t = Complex.exp (c * t) := by
      unfold integerBridgePhase c
      congr 1
      ring
    simp_rw [hPhase]
    rw [integral_exp_mul_complex hc, hPeriod, sub_self, zero_div, ite_eq_right h]

/-- The characteristic function of the integer increment law, with the
same sign convention as `integerBridgePhase`. -/
def integerBridgeCharacteristic (μ : Measure ℤ) (t : ℝ) : ℂ :=
  ∫ x : ℤ, integerBridgePhase x t ∂μ

/-- The characteristic function of the sum of the actual independent
increments is the `n`th power of the one-increment characteristic function. -/
theorem integerBridgeCharacteristic_sum_pi {n : ℕ} (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    (∫ x : Fin n → ℤ, integerBridgePhase (∑ i, x i) t ∂(Measure.pi fun _ => μ)) =
      (integerBridgeCharacteristic μ t) ^ n := by
  have hPhase (x : Fin n → ℤ) : integerBridgePhase (∑ i, x i) t =
      ∏ i, integerBridgePhase (x i) t := by
    simp only [integerBridgePhase, Int.cast_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hPhase]
  rw [integral_fin_nat_prod_eq_prod (fun (_ : Fin n) (x : ℤ) => integerBridgePhase x t)]
  simp [integerBridgeCharacteristic]

private theorem integerBridgePhase_add (a b : ℤ) (t : ℝ) :
    integerBridgePhase (a + b) t = integerBridgePhase a t * integerBridgePhase b t := by
  simp only [integerBridgePhase, Int.cast_add, add_mul, Complex.exp_add]

/-- The lattice inversion formula for the actual finite product probability.
This uses the same one-increment law in each coordinate. -/
theorem integerBridge_probability_fourier {n : ℕ} (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (b : ℤ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ t in -Real.pi..Real.pi,
      (integerBridgeCharacteristic μ t) ^ n * integerBridgePhase (-b) t) =
    ν.real {x | ∑ i, x i = b} • (2 * Real.pi : ℂ) := by
  classical
  intro ν
  let X := Fin n → ℤ
  let S (x : X) : ℤ := ∑ i, x i
  let E : Set X := {x | S x = b}
  let F (t : ℝ) (x : X) := integerBridgePhase (S x - b) t
  let J := Set.uIoc (-Real.pi) Real.pi
  let ρ := (volume : Measure ℝ).restrict J
  have hE : MeasurableSet E := (countable_univ.mono (subset_univ E)).measurableSet
  have hF : Measurable (Function.uncurry F) := by
    have hInt : Measurable (fun x : X => ((S x - b : ℤ) : ℂ)) := measurable_of_countable _
    exact Complex.continuous_exp.measurable.comp
      (((hInt.comp measurable_snd).mul
        (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul measurable_const)
  let : IsFiniteMeasure ρ := ⟨by
    have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp [ρ, J, Set.uIoc_of_le hOrder, Real.volume_Ioc]⟩
  have hInt : Integrable (Function.uncurry F) (ρ.prod ν) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      simp [Function.uncurry, F])
  have hInside (t : ℝ) :
      (∫ x, F t x ∂ν) = (integerBridgeCharacteristic μ t) ^ n * integerBridgePhase (-b) t := by
    calc
      (∫ x, F t x ∂ν) =
          ∫ x : X, integerBridgePhase (∑ i, x i) t * integerBridgePhase (-b) t ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          integerBridgePhase_add (S x) (-b) t)
      _ = _ := by rw [integral_mul_const, integerBridgeCharacteristic_sum_pi]
  have hOut (x : X) : (∫ t in -Real.pi..Real.pi, F t x) =
      E.indicator (fun _ => (2 * Real.pi : ℂ)) x := by
    change (∫ t in -Real.pi..Real.pi, integerBridgePhase (S x - b) t) = _
    rw [integral_integerBridgePhase]
    by_cases hx : S x = b
    · simp [hx, E, Set.indicator]
    · simp [hx, E, Set.indicator, sub_eq_zero]
  simp_rw [← hInside]
  rw [intervalIntegral_integral_swap hInt]
  simp_rw [hOut]
  exact integral_indicator_const _ hE

end WP.V5.Brownian.BC
