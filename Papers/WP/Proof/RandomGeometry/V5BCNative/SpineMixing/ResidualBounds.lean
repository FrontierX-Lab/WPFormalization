import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Elementary Doeblin residual bounds for bounded measurable observables.
No desired mixing/contraction conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Brownian.SpineMixing
open Set MeasureTheory
open scoped ENNReal

lemma integrable_of_global_interval {α:Type u} [MeasurableSpace α] (μ:Measure α)
    [IsFiniteMeasure μ] (g:α→ℝ) (hg:Measurable g) (l r:ℝ)
    (hb:∀x,l≤g x ∧ g x≤r) : Integrable g μ := by
  apply Integrable.of_bound hg.aestronglyMeasurable (|l|+|r|)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith [(hb x).1,(hb x).2,neg_abs_le l,le_abs_self r,abs_nonneg l,abs_nonneg r]

lemma integral_global_interval {α:Type u} [MeasurableSpace α] (μ:Measure α)
    [IsFiniteMeasure μ] (g:α→ℝ) (hg:Measurable g) (l r:ℝ)
    (hb:∀x,l≤g x ∧ g x≤r) :
    μ.real univ*l≤∫x,g x ∂μ ∧ (∫x,g x ∂μ)≤μ.real univ*r := by
  have hi:=integrable_of_global_interval μ g hg l r hb
  constructor
  · simpa only [integral_const,smul_eq_mul] using
      integral_mono (integrable_const l) hi (fun x=>(hb x).1)
  · simpa only [integral_const,smul_eq_mul] using
      integral_mono hi (integrable_const r) (fun x=>(hb x).2)

lemma probability_minorization_integral_bounds {α:Type u} [MeasurableSpace α]
    (μ ν:Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1) (hminor:ENNReal.ofReal ε • ν≤μ)
    (g:α→ℝ) (hg:Measurable g) (l r:ℝ) (hb:∀x,l≤g x ∧ g x≤r) :
    ε*(∫x,g x ∂ν)+(1-ε)*l≤∫x,g x ∂μ ∧
      (∫x,g x ∂μ)≤ε*(∫x,g x ∂ν)+(1-ε)*r := by
  let :=ν.smul_finite (c:=ENNReal.ofReal ε) ENNReal.ofReal_ne_top
  let σ:Measure α:=μ-ENNReal.ofReal ε • ν
  have hadd:σ+ENNReal.ofReal ε • ν=μ:=Measure.sub_add_cancel_of_le hminor
  have he:=integral_add_measure (integrable_of_global_interval σ g hg l r hb)
    (integrable_of_global_interval (ENNReal.ofReal ε • ν) g hg l r hb)
  rw [hadd,integral_smul_measure,ENNReal.toReal_ofReal hε,smul_eq_mul] at he
  have hle:ENNReal.ofReal ε≤1:=by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hε1
  have hmass:σ.real univ=1-ε := by
    rw [measureReal_def]
    dsimp only [σ]
    rw [Measure.sub_apply MeasurableSet.univ hminor,measure_univ,Measure.smul_apply,
      smul_eq_mul,measure_univ,mul_one,ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
      ENNReal.toReal_one,ENNReal.toReal_ofReal hε]
  have hbnd:=integral_global_interval σ g hg l r hb
  rw [hmass] at hbnd
  constructor <;> linarith [hbnd.1,hbnd.2,he]

end WP.V5.Brownian.SpineMixing
