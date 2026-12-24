import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Positive physical spectral coefficient rows on counting and product
measures have their literal weighted square-norm formulas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat

/-- The squared norm of the true complex L² class equals its square
integral, for the literal representative supplied to the class. -/
theorem complex_memLp_two_norm_sq_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X→ℂ) (ha : MemLp a 2 μ) :
    ‖ha.toLp a‖^2=∫ x, ‖a x‖^2 ∂μ := by
  let u := ha.toLp a
  calc
    _ = (⟪u,u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜:=ℂ) u
    _ = ∫ x, ‖u x‖^2 ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      change Complex.reCLM (∫ x, ⟪u x,u x⟫_ℂ ∂μ)=_
      rw [←Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜:=ℂ) (u x)).symm
    _ = _ := integral_congr_ae (ha.coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

/-- Bounded nonnegative spectral weights preserve the true countable
point coefficient row and its norm is exactly the weighted multiplicity sum. -/
theorem positive_weighted_count_row
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (a : X→ℂ) (w : X→ℝ) (M : ℝ) (hw : ∀ x, 0≤w x ∧ w x≤M)
    (hMass : (∑' x, ENNReal.ofReal (‖a x‖^2))<⊤) :
    let b (x : X) := (Real.sqrt (w x):ℂ)*a x
    ∃ hb : MemLp b 2 Measure.count, ‖hb.toLp b‖^2=∑' x,w x*‖a x‖^2 := by
  intro b
  have hi : Integrable (fun x => ‖a x‖^2) Measure.count := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,lintegral_count]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hMass
  have hRead (x : X) : ‖b x‖^2=w x*‖a x‖^2 := by
    simp only [b,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw x).1]
  have hM : Integrable (fun x => ‖b x‖^2) Measure.count := by
    apply (hi.const_mul M).mono' (measurable_of_countable _).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),hRead]
      exact mul_le_mul_of_nonneg_right (hw x).2 (sq_nonneg _)
  have hb : MemLp b 2 Measure.count :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2 hM
  refine ⟨hb,?_⟩
  rw [complex_memLp_two_norm_sq_integral _ _ hb,integral_countable hM]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,hRead]

/-- The exact finite cusp family of continuous spectral coefficients
uses product volume with counting measure and the literal finite sum. -/
theorem positive_finite_cusp_product_row
    {n : ℕ} (a : ℝ→Fin n→ℂ) (ha : ∀ j, Measurable (fun r => a r j))
    (hA : Integrable (fun r => ∑ j, ‖a r j‖^2)) :
    let ν := (volume : Measure ℝ).prod (Measure.count : Measure (Fin n))
    let b (p : ℝ×Fin n) := a p.1 p.2
    ∃ hb : MemLp b 2 ν, ‖hb.toLp b‖^2=∫ r : ℝ, ∑ j, ‖a r j‖^2 := by
  intro ν b
  have hBm : Measurable b := measurable_from_prod_countable_left ha
  have hI : Integrable (fun p => ‖b p‖^2) ν := by
    apply (integrable_prod_iff ((hBm.norm.pow_const 2).aestronglyMeasurable)).2
    refine ⟨ae_of_all _ fun r => ?_,?_⟩
    · exact integrable_count_iff.mpr (summable_of_finite_support (Set.toFinite _))
    · simpa only [Real.norm_of_nonneg (sq_nonneg _),integral_count] using hA
  have hb : MemLp b 2 ν := (memLp_two_iff_integrable_sq_norm hBm.aestronglyMeasurable).2 hI
  refine ⟨hb,?_⟩
  rw [complex_memLp_two_norm_sq_integral _ _ hb,integral_prod _ hI]
  simp only [integral_count,b]

end WP.V5.Stage1.RegularizedHeat
