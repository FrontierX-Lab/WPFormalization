import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A shifted exponential tail gives a fifth moment, in the form needed
for a degree-polynomial spatial Galton–Watson displacement estimate. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- A single integrable comparison integral bounds all fifth moments
with the same exponential tail. -/
theorem lintegral_absPowFive_le_of_exponential_tail {α : Type*} [MeasurableSpace α]
    (D : ℝ≥0∞) (hD : D ≠ ∞) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (μ : Measure α) (f : α → ℝ), Measurable f →
      (∀ t : ℝ, 0 < t → μ {x | t < |f x|} ≤ D * ENNReal.ofReal (Real.exp (-t / 2))) →
      (∫⁻ x, ENNReal.ofReal (|f x| ^ 5) ∂μ) ≤ M := by
  let g (t : ℝ) := 5 * t ^ 4
  let q (t : ℝ) := Real.exp (-t / 2) * g t
  have hq : IntegrableOn q (Ioi 0) := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
      (s := (4 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    refine Integrable.congr (hbase.const_mul 5) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [q,g]
    rw [show t ^ (4 : ℝ) = t ^ (4 : ℕ) from Real.rpow_natCast t 4, Real.rpow_one]
    have he : -(1 / 2 : ℝ) * t = -t / 2 := by ring
    rw [he]
    ring
  have hqpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    positivity
  have hqFin : (∫⁻ t in Ioi 0, ENNReal.ofReal (q t)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hq.aestronglyMeasurable hqpos).mpr hq
  refine ⟨D * (∫⁻ t in Ioi 0, ENNReal.ofReal (q t)),ENNReal.mul_ne_top hD hqFin,?_⟩
  intro μ f hf htail
  have hg : Continuous g := continuous_const.mul (continuous_id.pow 4)
  have hMeas : Measurable q :=
    ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul hg).measurable
  have hfAbs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t :=
    ae_of_all _ fun _ => by positivity
  have hpow (v : ℝ) : (∫ t in 0..v, g t) = v ^ 5 := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_of_all μ fun x => abs_nonneg (f x)) hfAbs.aemeasurable
    (fun v _ => hg.intervalIntegrable _ _) hnn
  simp only [hpow] at hlayer
  rw [hlayer, ← lintegral_const_mul _ hMeas.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htn : 0 ≤ g t := by positivity
  change μ {a | t < |f a|} * ENNReal.ofReal (g t) ≤ D * ENNReal.ofReal (q t)
  rw [show q t = Real.exp (-t / 2) * g t from rfl,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc]
  exact mul_le_mul' (htail t ht) le_rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
