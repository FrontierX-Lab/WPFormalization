import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

universe u
variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate the genuine compact-domain integral. All uniform bounds are
obtained from the given joint C1 regularity on a compact parameter neighborhood. -/
theorem hasFDerivAt_setIntegral_compact (f : H × ℝ → E) (hf : ContDiff ℝ 1 f)
    {K : Set ℝ} (hK : IsCompact K) (x : H) :
    HasFDerivAt (fun y => ∫ t in K, f (y,t))
      (∫ t in K, (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ H ℝ)) x := by
  let D : H × ℝ → H →L[ℝ] E := fun p =>
    (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hD : Continuous D := by
    have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 0) (by norm_num)).continuous
    exact hd.clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn hD.continuousOn
  have hF (y : H) : Continuous (fun t : ℝ => f (y,t)) := hf.continuous.comp (by fun_prop)
  have hDx (y : H) : Continuous (fun t : ℝ => D (y,t)) := hD.comp (by fun_prop)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := closedBall x 1) (F := fun y t => f (y,t)) (F' := fun y t => D (y,t))
    (bound := fun _ => C) (closedBall_mem_nhds _ (by norm_num))
  · exact Filter.Eventually.of_forall (fun y => (hF y).aestronglyMeasurable)
  · exact (hF x).continuousOn.integrableOn_compact hK
  · exact (hDx x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const hK.measure_ne_top
  · exact Filter.Eventually.of_forall fun t y _ =>
      (hf.differentiable (by norm_num) (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

/-- Joint Cn regularity alone makes the integral over any fixed compact real
set Cn. The result allows arbitrary real normed targets. -/
theorem contDiff_setIntegral_compact (n : ℕ) (f : H × ℝ → E)
    (hf : ContDiff ℝ n f) {K : Set ℝ} (hK : IsCompact K) :
    ContDiff ℝ n (fun y => ∫ t in K, f (y,t)) := by
  induction n generalizing E with
  | zero =>
    exact contDiff_zero.mpr (continuous_parametric_integral_of_continuous (f := fun y t => f (y,t)) hf.continuous hK)
  | succ n ih =>
    let D : H × ℝ → H →L[ℝ] E := fun p =>
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hD : ContDiff ℝ n D := by
      exact (hf.fderiv_right (m := n) (by norm_num)).clm_comp contDiff_const
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun y => ∫ t in K, D (y,t), ih D hD, ?_⟩
    intro y
    exact hasFDerivAt_setIntegral_compact f (hf.of_le (by norm_num)) hK y

theorem contDiff_infty_setIntegral_compact (f : H × ℝ → E)
    (hf : ContDiff ℝ ∞ f) {K : Set ℝ} (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun y => ∫ t in K, f (y,t)) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_setIntegral_compact n f (hf.of_le (by simp)) hK

end WP.Analysis.CompactPlanePrimitive
