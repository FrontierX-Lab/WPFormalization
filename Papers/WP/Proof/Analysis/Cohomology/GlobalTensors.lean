import Papers.WP.Proof.Analysis.Cohomology.AtlasForms
import Papers.WP.Proof.Geometry.HyperplaneGlobalCurvature

/-! Atlas-compatible forms are actual fields of continuous alternating tensors
on the intrinsic tangent spaces of the same original projective line. The
realization is independent of the selected chart and recovers exactly the
original smooth chart forms under actual manifold pullback. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveDeRham
open ProjectiveNodal SmoothForms FubiniStudy Filter Set
open scoped ContDiff Topology Manifold

theorem chart_derivative_transition (i j : Bool) (p : PLine)
    (hi : p ∈ (lineChart i).source) (hj : p ∈ (lineChart j).source) :
    mvfderiv projectiveRealModel (lineChart j) p =
      (fderiv ℝ (lineTransition i j) (lineChart i p)).comp
        (mvfderiv projectiveRealModel (lineChart i) p) := by
  rw [mvfderiv_eq_chart i (lineChart j) p hi (lineChart_real_differentiable j p hj)]
  have he : ((lineChart j) ∘ pointPatch i) =ᶠ[𝓝 (lineChart i p)] lineTransition i j := by
    filter_upwards [(lineOverlap_isOpen i j).mem_nhds
      (chart_coordinate_mem_overlap i j p hi hj)] with z hz
    exact lineChart_transition_formula i j z hz
  rw [he.fderiv_eq]

/-- The actual tensor field represented using a specified chart. -/
def tensorInChart {n : ℕ} (w : atlasForms n) (i : Bool) (p : PLine) :
    TangentSpace projectiveRealModel p [⋀^Fin n]→L[ℝ] ℂ :=
  ((w.val i).val (lineChart i p)).compContinuousLinearMap
    (mvfderiv projectiveRealModel (lineChart i) p)

theorem tensorInChart_independent {n : ℕ} (w : atlasForms n) (i j : Bool) (p : PLine)
    (hi : p ∈ (lineChart i).source) (hj : p ∈ (lineChart j).source) :
    tensorInChart w i p = tensorInChart w j p := by
  have hc := compatible w i j (lineChart i p) (chart_coordinate_mem_overlap i j p hi hj)
  unfold tensorInChart
  rw [hc, chart_coordinate_change i j p hi hj, chart_derivative_transition i j p hi hj]
  rfl

/-- The global alternating tensor field on the actual projective tangent bundle. -/
def globalTensor {n : ℕ} (w : atlasForms n) (p : PLine) :
    TangentSpace projectiveRealModel p [⋀^Fin n]→L[ℝ] ℂ :=
  tensorInChart w (preferredChart p) p

theorem globalTensor_eq_chart {n : ℕ} (w : atlasForms n) (i : Bool) (p : PLine)
    (hp : p ∈ (lineChart i).source) : globalTensor w p = tensorInChart w i p :=
  tensorInChart_independent w _ i p (preferredChart_mem p) hp

/-- Pullback of the actual tensor field by the actual projective parametrization. -/
def globalTensorPatchPullback {n : ℕ} (w : atlasForms n) (i : Bool) (z : ℂ) :
    ℂ [⋀^Fin n]→L[ℝ] ℂ :=
  (globalTensor w (pointPatch i z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)

theorem globalTensorPatchPullback_eq {n : ℕ} (w : atlasForms n) (i : Bool) (z : ℂ) :
    globalTensorPatchPullback w i z = (w.val i).val z := by
  rw [globalTensorPatchPullback, globalTensor_eq_chart w i _ (pointPatch_mem_lineChart i z)]
  apply ContinuousAlternatingMap.ext
  intro v
  change (w.val i).val (lineChart i (pointPatch i z))
    (fun k => mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k))) = _
  rw [lineChart_pointPatch]
  have hv : (fun k => mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k))) = v := by
    funext k
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (v k)) (chart_patch_derivative_identity i z)
  rw [hv]

theorem globalTensorPatchPullback_smooth {n : ℕ} (w : atlasForms n) (i : Bool) :
    ContDiff ℝ ∞ (globalTensorPatchPullback w i) := by
  have he : globalTensorPatchPullback w i = (w.val i).val :=
    funext (globalTensorPatchPullback_eq w i)
  rw [he]
  exact smooth ℂ ℂ (w.val i)

theorem globalTensor_injective (n : ℕ) : Function.Injective (@globalTensor n) := by
  intro w v h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  rw [← globalTensorPatchPullback_eq w i z, ← globalTensorPatchPullback_eq v i z]
  exact congrArg (fun t => (t (pointPatch i z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)) h

/-- The defined global differential pulls back to the ordinary exterior
derivative in every genuine projective chart. -/
theorem globalDifferential_pullback (n : ℕ) (w : atlasForms n) (i : Bool) (z : ℂ) :
    globalTensorPatchPullback (atlasDifferential n w) i z =
      extDeriv (globalTensorPatchPullback w i) z := by
  rw [globalTensorPatchPullback_eq]
  have he : globalTensorPatchPullback w i = (w.val i).val :=
    funext (globalTensorPatchPullback_eq w i)
  rw [he]
  rfl

end WP.Geometry.ProjectiveDeRham
