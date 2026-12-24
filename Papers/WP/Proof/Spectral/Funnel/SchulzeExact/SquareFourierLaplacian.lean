import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UnitFourierDerivative
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod

/-! The compact chart Fourier symbol of the Euclidean Laplacian follows
by Fubini and the exact one-dimensional boundary cancellation. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set UnitAddTorus

namespace WP.V5.Spectral.SchulzeExact

private abbrev unitCellMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private def axisKernel (n : ℤ) (x : ℝ) : ℂ := fourier (-n) (x : UnitAddCircle)

private theorem continuous_axisKernel (n : ℤ) : Continuous (axisKernel n) :=
  (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' 1)

private def squareKernel (n : Fin 2 → ℤ) (p : ℝ × ℝ) : ℂ :=
  axisKernel (n 0) p.1 * axisKernel (n 1) p.2

def squareFourierCoeff (u : ℝ × ℝ → ℂ) (n : Fin 2 → ℤ) : ℂ :=
  ∫ p, squareKernel n p * u p ∂unitCellMeasure.prod unitCellMeasure

private theorem integrable_squareKernel_mul (u : ℝ × ℝ → ℂ) (hu : Continuous u)
    (n : Fin 2 → ℤ) : Integrable (fun p => squareKernel n p * u p)
      (unitCellMeasure.prod unitCellMeasure) := by
  have h : Continuous (fun p : ℝ × ℝ => squareKernel n p * u p) :=
    (((continuous_axisKernel (n 0)).comp continuous_fst).mul
      ((continuous_axisKernel (n 1)).comp continuous_snd)).mul hu
  rw [unitCellMeasure, Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem unit_axis_second_derivative (u v w : ℝ → ℂ)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (hw : Continuous w) (hU : u 1 = u 0) (hV : v 1 = v 0) (n : ℤ) :
    (∫ x, axisKernel n x * w x ∂unitCellMeasure) =
      -((2 * Real.pi * (n : ℂ)) ^ 2) * ∫ x, axisKernel n x * u x ∂unitCellMeasure := by
  have hRead (f : ℝ → ℂ) : fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f n =
      ∫ x, axisKernel n x * f x ∂unitCellMeasure := by
    rw [fourierCoeffOn_eq_integral]
    have hPeriod : (1 : ℝ) - 0 = 1 := sub_zero _
    rw [hPeriod]
    simp only [div_one, one_smul, smul_eq_mul,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), unitCellMeasure, axisKernel]
  rw [← hRead,← hRead]
  exact unit_fourierCoeff_second_derivative u v w hu hv hw hU hV n

/-- The true horizontal second derivative multiplies the two-dimensional
coefficient by its exact horizontal quadratic weight. -/
theorem squareFourierCoeff_second_horizontal (u v w : ℝ × ℝ → ℂ)
    (hU : Continuous u) (hW : Continuous w)
    (hu : ∀ t x, HasDerivAt (fun y => u (y, t)) (v (x, t)) x)
    (hv : ∀ t x, HasDerivAt (fun y => v (y, t)) (w (x, t)) x)
    (hEndU : ∀ t, u (1, t) = u (0, t)) (hEndV : ∀ t, v (1, t) = v (0, t))
    (n : Fin 2 → ℤ) : squareFourierCoeff w n =
      -((2 * Real.pi * (n 0 : ℂ)) ^ 2) * squareFourierCoeff u n := by
  rw [squareFourierCoeff, squareFourierCoeff,
    integral_prod_symm _ (integrable_squareKernel_mul w hW n),
    integral_prod_symm _ (integrable_squareKernel_mul u hU n),← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have h := unit_axis_second_derivative (fun x => u (x, y)) (fun x => v (x, y))
    (fun x => w (x, y)) (hu y) (hv y) (hW.comp (continuous_id.prodMk continuous_const))
    (hEndU y) (hEndV y) (n 0)
  simp_rw [squareKernel, mul_assoc]
  simp_rw [mul_left_comm (axisKernel (n 0) _) (axisKernel (n 1) y), integral_const_mul, h]
  ring

/-- The true vertical second derivative multiplies the same coefficient
by its exact vertical quadratic weight. -/
theorem squareFourierCoeff_second_vertical (u v w : ℝ × ℝ → ℂ)
    (hU : Continuous u) (hW : Continuous w)
    (hu : ∀ t x, HasDerivAt (fun y => u (t, y)) (v (t, x)) x)
    (hv : ∀ t x, HasDerivAt (fun y => v (t, y)) (w (t, x)) x)
    (hEndU : ∀ t, u (t, 1) = u (t, 0)) (hEndV : ∀ t, v (t, 1) = v (t, 0))
    (n : Fin 2 → ℤ) : squareFourierCoeff w n =
      -((2 * Real.pi * (n 1 : ℂ)) ^ 2) * squareFourierCoeff u n := by
  rw [squareFourierCoeff, squareFourierCoeff,
    integral_prod _ (integrable_squareKernel_mul w hW n),
    integral_prod _ (integrable_squareKernel_mul u hU n),← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have h := unit_axis_second_derivative (fun y => u (x, y)) (fun y => v (x, y))
    (fun y => w (x, y)) (hu x) (hv x) (hW.comp (continuous_const.prodMk continuous_id))
    (hEndU x) (hEndV x) (n 1)
  simp_rw [squareKernel, mul_assoc, integral_const_mul, h]
  ring

/-- The square coefficient is the genuine Hilbert torus coefficient for
any function lifted from that torus. The measure is the same period-one
Haar measure as in `mFourierBasis`. -/
theorem squareFourierCoeff_eq_torus (u : UnitAddTorus (Fin 2) → ℂ) (n : Fin 2 → ℤ) :
    squareFourierCoeff (fun p => u (fun i =>
      ((finTwoArrowEquiv ℝ).symm p i : ℝ))) n = mFourierCoeff u n := by
  rw [squareFourierCoeff, mFourierCoeff_eq_integral _ _ (fun _ => 0)]
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hE := measurePreserving_piFinTwo (fun _ : Fin 2 => unitCellMeasure)
  have hMeasure : (volume : Measure (Fin 2 → ℝ)).restrict
      {x | ∀ i, x i ∈ Ioc ((fun _ : Fin 2 => (0 : ℝ)) i) (((fun _ : Fin 2 => (0 : ℝ)) i) + 1)} =
      Measure.pi fun _ => unitCellMeasure := by
    have he : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi (fun _ => Ioc (0 : ℝ) 1) := by
      ext x
      simp [Set.mem_pi]
    change (volume : Measure (Fin 2 → ℝ)).restrict
      {x | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} = _
    rw [he, volume_pi, Measure.restrict_pi_pi]
  rw [hMeasure]
  rw [← (MeasurePreserving.symm e hE).integral_comp']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  have he : e.symm p = (finTwoArrowEquiv ℝ).symm p := by
    funext i
    fin_cases i <;> rfl
  change squareKernel n p * u (fun i => ((finTwoArrowEquiv ℝ).symm p i : ℝ)) =
    mFourier (-n) (fun i => (e.symm p i : ℝ)) • u (fun i => (e.symm p i : ℝ))
  rw [he]
  simp [squareKernel, axisKernel, mFourier, Fin.prod_univ_two, smul_eq_mul, finTwoArrowEquiv]

private theorem squareFourierCoeff_add (u v : ℝ × ℝ → ℂ) (hu : Continuous u)
    (hv : Continuous v) (n : Fin 2 → ℤ) :
    squareFourierCoeff (fun p => u p + v p) n = squareFourierCoeff u n + squareFourierCoeff v n := by
  simp only [squareFourierCoeff, mul_add]
  exact integral_add (integrable_squareKernel_mul u hu n) (integrable_squareKernel_mul v hv n)

private theorem squareFourierCoeff_const_mul (u : ℝ × ℝ → ℂ) (a : ℂ) (n : Fin 2 → ℤ) :
    squareFourierCoeff (fun p => a * u p) n = a * squareFourierCoeff u n := by
  simp only [squareFourierCoeff,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => mul_left_comm _ _ _

/-- The scaled Euclidean Laplacian has exactly the inverse of the fixed
Fourier smoothing weight. Both derivatives may be calculated first on
smooth compact graph tests on the physical chart. -/
theorem squareFourierCoeff_inverse_quadratic_symbol (u v₁ v₂ w₁ w₂ : ℝ × ℝ → ℂ)
    (hU : Continuous u) (hW₁ : Continuous w₁) (hW₂ : Continuous w₂)
    (hu₁ : ∀ t x, HasDerivAt (fun y => u (y, t)) (v₁ (x, t)) x)
    (hv₁ : ∀ t x, HasDerivAt (fun y => v₁ (y, t)) (w₁ (x, t)) x)
    (hu₂ : ∀ t x, HasDerivAt (fun y => u (t, y)) (v₂ (t, x)) x)
    (hv₂ : ∀ t x, HasDerivAt (fun y => v₂ (t, y)) (w₂ (t, x)) x)
    (hEndU₁ : ∀ t, u (1, t) = u (0, t)) (hEndV₁ : ∀ t, v₁ (1, t) = v₁ (0, t))
    (hEndU₂ : ∀ t, u (t, 1) = u (t, 0)) (hEndV₂ : ∀ t, v₂ (t, 1) = v₂ (t, 0))
    (n : Fin 2 → ℤ) :
    squareFourierCoeff (fun p => u p + (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (w₁ p + w₂ p)) n =
      (1 + (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) * squareFourierCoeff u n := by
  let a : ℂ := -((2 * Real.pi : ℂ) ^ 2)⁻¹
  let w (p : ℝ × ℝ) := w₁ p + w₂ p
  have hW : Continuous w := hW₁.add hW₂
  change squareFourierCoeff (fun p => u p + a * w p) n = _
  rw [squareFourierCoeff_add u (fun p => a * w p) hU (continuous_const.mul hW),
    squareFourierCoeff_const_mul w a, show w = fun p => w₁ p + w₂ p from rfl,
    squareFourierCoeff_add w₁ w₂ hW₁ hW₂,
    squareFourierCoeff_second_horizontal u v₁ w₁ hU hW₁ hu₁ hv₁ hEndU₁ hEndV₁ n,
    squareFourierCoeff_second_vertical u v₂ w₂ hU hW₂ hu₂ hv₂ hEndU₂ hEndV₂ n]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [a]
  field_simp [hpi]
  ring

end WP.V5.Spectral.SchulzeExact
