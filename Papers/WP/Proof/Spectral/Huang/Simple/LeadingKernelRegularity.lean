import Papers.WP.Proof.Spectral.Huang.Classical.NonseparatingVolumeClassical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open MeasureTheory Real

lemma simple_leading_kernel_measurable : Measurable simpleLeadingKernel := by
  unfold simpleLeadingKernel
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)

lemma simple_leading_kernel_bound (x:ℝ)(hx:0 ≤ x) : |simpleLeadingKernel x| ≤ exp x := by
  by_cases hz:x=0
  · simp [simpleLeadingKernel,hz]
  have hp:0<x:=lt_of_le_of_ne hx (Ne.symm hz)
  have hhalf:0 ≤ sinh (x/2):=sinh_nonneg_iff.mpr (by linarith)
  have he:exp (-(x/2))=exp (x/2)*exp (-x):=by rw [←exp_add];congr 1;ring
  have hh:1-exp (-x) ≤ x:=by linarith [add_one_le_exp (-x)]
  have hn:2*sinh (x/2) ≤ exp (x/2)*x:=by
    rw [sinh_eq,he]
    nlinarith [mul_le_mul_of_nonneg_left hh (exp_pos (x/2)).le]
  have hq0:0 ≤ 2*sinh (x/2)/x:=by positivity
  have hq:2*sinh (x/2)/x ≤ exp (x/2):=(div_le_iff₀ hp).mpr (by nlinarith)
  rw [simpleLeadingKernel,ite_eq_right hz,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (exp (x/2))^2:=pow_le_pow_left₀ hq0 hq 2
    _ = exp x:=by rw [pow_two,←exp_add];congr 1;ring

end WP.V5.Spectral.RetainedProof
