import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! An entire realization of the regular part of the exponential integral.
The apparent singularity in (1−e⁻ᶻᵗ)/t is removed by a bounded double integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped _root_.Topology ENNReal

private def expIntegralUnitMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 1)

private instance : IsFiniteMeasure expIntegralUnitMeasure :=
  ⟨by simp [expIntegralUnitMeasure,Real.volume_Ioc]⟩

private def expIntegralSquareMeasure : Measure (ℝ×ℝ) :=
  expIntegralUnitMeasure.prod expIntegralUnitMeasure

private instance : IsFiniteMeasure expIntegralSquareMeasure := by unfold expIntegralSquareMeasure; infer_instance

private def expIntegralSquareCoordinate (x : ℝ×ℝ) : ℝ := -(x.1*x.2)

private theorem expIntegralSquareCoordinate_exponential_integrable (s : ℝ) :
    Integrable (fun x => exp (s*expIntegralSquareCoordinate x)) expIntegralSquareMeasure := by
  have hM : Measurable (fun x=>exp (s*expIntegralSquareCoordinate x)) := by
    unfold expIntegralSquareCoordinate
    fun_prop
  refine (integrable_const (exp |s|)).mono' hM.aestronglyMeasurable ?_
  have h : ∀ᵐ x ∂expIntegralUnitMeasure, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hm : ∀ᵐ p ∂expIntegralSquareMeasure, p∈Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 := by
    unfold expIntegralSquareMeasure
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).2
    exact h.mono (fun a ha=>h.mono (fun b hb=>⟨ha,hb⟩))
  filter_upwards [hm] with x hx
  have h1 := hx.1
  have h2 := hx.2
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hprod0 : 0≤x.1*x.2 := mul_nonneg h1.1.le h2.1.le
  have hprod1 : x.1*x.2≤1 := by nlinarith [mul_le_mul h1.2 h2.2 h2.1.le (by norm_num : (0:ℝ)≤1)]
  have habs : |expIntegralSquareCoordinate x|≤1 := by
    dsimp [expIntegralSquareCoordinate]
    rwa [abs_neg,abs_of_nonneg hprod0]
  calc
    _ ≤ |s*expIntegralSquareCoordinate x| := le_abs_self _
    _ ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) habs

/-- Entire regular factor of E1 at zero. The compact time representation
extends the real kernel by its genuinely removable value. -/
def expIntegralRegularComplex (z : ℂ) : ℂ :=
  z*complexMGF expIntegralSquareCoordinate expIntegralSquareMeasure z

theorem expIntegralRegularComplex_analyticAt (z : ℂ) : AnalyticAt ℂ expIntegralRegularComplex z := by
  have hFull : integrableExpSet expIntegralSquareCoordinate expIntegralSquareMeasure = univ := by
    apply Set.eq_univ_of_forall
    exact expIntegralSquareCoordinate_exponential_integrable
  unfold expIntegralRegularComplex
  apply analyticAt_id.mul
  apply analyticAt_complexMGF
  rw [hFull,interior_univ]
  exact mem_univ _

@[simp] theorem expIntegralRegularComplex_zero : expIntegralRegularComplex 0=0 := by simp [expIntegralRegularComplex]

theorem expIntegralRegularComplex_ofReal (q : ℝ) (hq : 0<q) :
    expIntegralRegularComplex (q:ℂ) = Complex.ofReal (∫ t in (0:ℝ)..1, (1-exp (-q*t))/t) := by
  have hMGF : complexMGF expIntegralSquareCoordinate expIntegralSquareMeasure (q:ℂ) =
      Complex.ofReal (∫ p, exp (q*expIntegralSquareCoordinate p) ∂expIntegralSquareMeasure) := by
    unfold complexMGF
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    change Complex.exp ((q:ℂ)*(expIntegralSquareCoordinate p:ℂ)) =
      Complex.ofReal (Real.exp (q*expIntegralSquareCoordinate p))
    rw [Complex.ofReal_exp,Complex.ofReal_mul]
  unfold expIntegralRegularComplex
  rw [hMGF,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hF := integral_prod (fun p=>exp (q*expIntegralSquareCoordinate p))
    (expIntegralSquareCoordinate_exponential_integrable q)
  change (q*(∫ p, exp (q*expIntegralSquareCoordinate p) ∂expIntegralSquareMeasure)) = _
  unfold expIntegralSquareMeasure
  rw [hF,←integral_const_mul,intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  unfold expIntegralUnitMeasure
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht0 : 0<t := ht.1
  have hc : -q*t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq.ne') ht0.ne'
  change q*(∫ u in Ioc (0:ℝ) 1, exp (q*(-(t*u)))) = _
  have he : (∫ u in Ioc (0:ℝ) 1, exp (q*(-(t*u)))) =
      ∫ u in (0:ℝ)..1, exp ((-q*t)*u) := by
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_mul_left (f:=Real.exp) hc]
  rw [mul_zero,mul_one,smul_eq_mul,_root_.integral_exp,Real.exp_zero]
  field_simp
  ring

end WP.V5.Stage1.RegularizedHeat
