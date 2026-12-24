import Papers.WP.Proof.Geometry.ProjectiveChartTransition

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter Complex ContinuousAlternatingMap
open scoped Manifold ContDiff ComplexConjugate

lemma local_curvature_inverse (z : ℂ) (hz : z≠0) (v : Fin 2 → ℂ) :
    extDeriv connectionForm z⁻¹ (fun k => -v k/z^2)=extDeriv connectionForm z v := by
  have hcz : conj z≠0 := by simpa using hz
  have hd : (denominator z⁻¹:ℂ)=(denominator z:ℂ)/(z*conj z) := by
    rw [denominator_complex,denominator_complex]
    simp only [map_inv₀]
    field_simp
    ring
  rw [extDeriv_connectionForm,extDeriv_connectionForm,hd]
  simp only [map_neg,map_div₀,map_pow]
  field_simp

/-- The actual complex-valued alternating two-form on intrinsic real tangent
spaces, expressed in a valid chart. -/
def curvatureInChart (i : Bool) (p : PLine) :
    TangentSpace projectiveRealModel p [⋀^Fin 2]→L[ℝ] ℂ :=
  (extDeriv connectionForm (lineChart i p)).compContinuousLinearMap
    (mvfderiv projectiveRealModel (lineChart i) p)

lemma curvatureInChart_independent (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    curvatureInChart i p=curvatureInChart j p := by
  by_cases hij : i=j
  · subst j
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv connectionForm (lineChart i p) (fun k => mvfderiv projectiveRealModel (lineChart i) p (v k))=
    extDeriv connectionForm (lineChart j p) (fun k => mvfderiv projectiveRealModel (lineChart j) p (v k))
  simp_rw [chart_coordinate_inverse i j hij p hi hj,chart_derivative_inverse i j hij p hi hj]
  exact (local_curvature_inverse _ (chart_coordinate_nonzero i j hij p hi hj) _).symm

/-- A global two-form on the same actual projective tangent bundle. -/
def hyperplaneGlobalCurvature (p : PLine) :
    TangentSpace projectiveRealModel p [⋀^Fin 2]→L[ℝ] ℂ :=
  curvatureInChart (preferredChart p) p

lemma hyperplaneGlobalCurvature_eq_chart (i : Bool) (p : PLine)
    (hp : p∈(lineChart i).source) : hyperplaneGlobalCurvature p=curvatureInChart i p :=
  curvatureInChart_independent _ i p (preferredChart_mem p) hp

lemma chart_patch_derivative_identity (i : Bool) (z : ℂ) :
    (mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)).comp
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)=ContinuousLinearMap.id ℝ ℂ := by
  have h := mvfderiv_comp z (lineChart_real_differentiable i _ (pointPatch_mem_lineChart i z))
    ((pointPatch_real_smooth i z).mdifferentiableAt (by simp))
  have he : (lineChart i) ∘ pointPatch i=id := funext (lineChart_pointPatch i)
  rw [he,mvfderiv_eq_fderiv,fderiv_id] at h
  exact h.symm

/-- The actual pullback by each projective patch, using its manifold derivative. -/
def curvaturePatchPullback (i : Bool) (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  (hyperplaneGlobalCurvature (pointPatch i z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)

lemma curvaturePatchPullback_eq (i : Bool) (z : ℂ) :
    curvaturePatchPullback i z=extDeriv connectionForm z := by
  rw [curvaturePatchPullback,hyperplaneGlobalCurvature_eq_chart i _ (pointPatch_mem_lineChart i z)]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv connectionForm (lineChart i (pointPatch i z))
    (fun k => mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k)))=_
  rw [lineChart_pointPatch]
  have hh := chart_patch_derivative_identity i z
  have hv : (fun k => mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k)))=v := by
    funext k
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (v k)) hh
  rw [hv]

lemma curvaturePatchPullback_contDiff (i : Bool) : ContDiff ℝ ∞ (curvaturePatchPullback i) := by
  have he : curvaturePatchPullback i=extDeriv connectionForm := funext (curvaturePatchPullback_eq i)
  rw [he]
  change ContDiff ℝ ∞ (fun z =>
    ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ ℂ ℂ (fderiv ℝ connectionForm z))
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ ℂ ℂ).contDiff.comp
    (connectionForm_contDiff.fderiv_right (by simp))

/-- Closedness of the global form, tested by the actual pullback in every
chart of the covering atlas. No global primitive is claimed. -/
lemma hyperplaneGlobalCurvature_closed (i : Bool) :
    extDeriv (curvaturePatchPullback i)=0 := by
  have he : curvaturePatchPullback i=extDeriv connectionForm := funext (curvaturePatchPullback_eq i)
  rw [he]
  exact extDeriv_extDeriv connectionForm_contDiff (by simp)

end WP.Geometry.FubiniStudy
