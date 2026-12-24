import Papers.WP.Proof.Local.AngularHalfHazard
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.HeadDisintegration

/-! Discount exactly the half-angle root cone under the original conditional source. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory

def keepBeforeHalf (f : Trajectory → ℝ) (x : SpineType) (ω : Trajectory) : ℝ :=
  if x.val ≤ halfType.val then (trajectoryCone halfType.val)ᶜ.indicator f ω else f ω

theorem measurable_keepBeforeHalf {f : Trajectory → ℝ} (hf : Measurable f) :
    Measurable (fun p : SpineType × Trajectory => keepBeforeHalf f p.1 p.2) :=
  Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const)
    ((hf.indicator (measurableSet_trajectoryCone _).compl).comp measurable_snd)
    (hf.comp measurable_snd)

theorem keepBeforeHalf_cases (f : Trajectory → ℝ) (x : SpineType) (ω : Trajectory) :
    keepBeforeHalf f x ω = 0 ∨ keepBeforeHalf f x ω = f ω := by
  classical
  unfold keepBeforeHalf indicator
  split_ifs <;> simp

theorem keepBeforeHalf_sq (f : Trajectory → ℝ) (x : SpineType) (ω : Trajectory) :
    keepBeforeHalf f x ω ^ 2 = keepBeforeHalf (fun w => f w ^ 2) x ω := by
  classical
  unfold keepBeforeHalf indicator
  split_ifs <;> simp

theorem keepBeforeHalf_integrable {f : Trajectory → ℝ} {μ : Measure Trajectory}
    (hi : Integrable f μ) (x : SpineType) : Integrable (keepBeforeHalf f x) μ := by
  unfold keepBeforeHalf
  by_cases hx : x.val ≤ halfType.val
  · simpa only [hx,↓reduceIte] using
      hi.indicator (measurableSet_trajectoryCone halfType.val).compl
  · simpa only [hx,↓reduceIte] using hi

theorem keepBeforeHalf_integral (S : SourceFamily) (x : SpineType)
    {f : Trajectory → ℝ} (hi : Integrable f (sourceKernel S x)) :
    (∫ ω, keepBeforeHalf f x ω ∂sourceKernel S x) =
      (∫ ω, f ω ∂sourceKernel S x) -
        halfHazard x * ∫ ω, f ω ∂sourceKernel S halfType := by
  by_cases hx : x.val ≤ halfType.val
  · have h := sourceTrajectoryLaw_restrict_cone x halfType hx (S x) (S halfType)
    change (sourceKernel S x).restrict _ = _ • sourceKernel S halfType at h
    have hq := div_nonneg (criticalH_native_pos _ halfType.property).le
      (criticalH_native_pos _ x.property).le
    simp only [keepBeforeHalf,hx,↓reduceIte,halfHazard]
    rw [integral_indicator (measurableSet_trajectoryCone _).compl,
      setIntegral_compl (measurableSet_trajectoryCone _) hi,h,integral_smul_measure,
      coneFactor,ENNReal.toReal_ofReal hq,smul_eq_mul]
  · simp only [keepBeforeHalf,hx,↓reduceIte,halfHazard,zero_mul,sub_zero]

theorem source_split_real (S : SourceFamily) (x : SpineType)
    {g : SpineStep × Trajectory → ℝ} (hg : Measurable g)
    (hi : Integrable (fun ω => g (ω 0, shiftTrajectory ω)) (sourceKernel S x)) :
    (∫ ω, g (ω 0, shiftTrajectory ω) ∂sourceKernel S x) =
      ∫ s, ∫ ω, g (s,ω) ∂sourceKernel S (nextAngle s) ∂actualStepKernel x := by
  have hm : Measurable (fun ω : Trajectory => (ω 0,shiftTrajectory ω)) :=
    (measurable_pi_apply 0).prodMk measurable_shiftTrajectory
  have hp : (sourceKernel S x).map (fun ω => (ω 0,shiftTrajectory ω)) =
      actualStepKernel x ⊗ₘ continuationKernel S := source_head_tail_joint S x (S x)
  have hj := (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mpr hi
  rw [hp] at hj
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable,hp,Measure.integral_compProd hj]
  rfl

end WP.V5.Brownian.BC.StationaryLabelPair
