import Papers.WP.Proof.Geometry.ActualCylinderWaistCalibration.Coordinates
import Papers.WP.Proof.Geometry.ActualCompactCalibration.CutoffScalars

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.CylinderCalibration
open WP.V5.Stage1.CompactCalibration

/-- Literal radial compact weighting with an arbitrary ordinary period
coordinate test eta. This definition alone asserts no global compactness
or quotient periodization. The positive coordinate guard is retained. -/
def waistCutoff (R:ℝ) (eta:ℝ → ℝ) (w:ℂ):ℝ:=
  if 0<w.im then eta (waistTime w)*radialCutoff (waistRadius w/R) else 0

/-- The actual directional derivative has NO eta-prime term: its period
coordinate derivative cancels genuinely against the Euclidean GG field. -/
theorem waistCutoff_euclidean_direction (R:ℝ) (hR:0<R) (eta:ℝ → ℝ)
    (w:ℂ) (hw:0<w.im) (heta:DifferentiableAt ℝ eta (waistTime w)):
    fderiv ℝ (waistCutoff R eta) w (waistField w)=
      eta (waistTime w)*deriv radialCutoff (waistRadius w/R)*
        Real.tanh (waistRadius w)/(R*w.im^2):=by
  have ht:=heta.hasDerivAt.comp_hasFDerivAt w
    ((waistTime_contDiffAt w hw).differentiableAt (by simp)).hasFDerivAt
  have hr:=((waistRadius_contDiffAt w hw).differentiableAt (by simp)).hasFDerivAt.mul_const R⁻¹
  have hk:=((radialCutoff_contDiff.differentiable (by simp) (waistRadius w/R)).hasDerivAt).comp_hasFDerivAt w hr
  have hf:=ht.mul hk
  have he:waistCutoff R eta =ᶠ[𝓝 w]
      (fun v:ℂ=>eta (waistTime v)*radialCutoff (waistRadius v/R)):=by
    filter_upwards [(Complex.continuous_im.tendsto w).eventually (Ioi_mem_nhds hw)] with v hv
    exact ite_eq_left hv
  have hf1:HasFDerivAt (fun v:ℂ=>eta (waistTime v)*radialCutoff (waistRadius v/R)) _ w:=hf
  rw [he.fderiv_eq,hf1.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
    smul_eq_mul,waistTime_euclidean_direction w hw,waistRadius_euclidean_direction w hw,
    mul_zero,zero_add]
  field_simp
  ring

/-- The precise density-scaled C/R error. The incorrect unweighted bound
|Dr(V)|<=1 is neither assumed nor asserted: V and y²V stay distinct. -/
theorem waistCutoff_uniform_error_bound:
    ∃C:ℝ,1≤C ∧ ∀(R:ℝ),0<R→∀(eta:ℝ → ℝ)(w:ℂ),0<w.im→
      DifferentiableAt ℝ eta (waistTime w)→
      |fderiv ℝ (waistCutoff R eta) w (waistField w)|≤
        C/R*|eta (waistTime w )| *(1/w.im^2):=by
  obtain ⟨C,hC,hder⟩:=radialCutoff_derivative_bounded
  refine ⟨C,hC,?_⟩
  intro R hR eta w hw heta
  rw [waistCutoff_euclidean_direction R hR eta w hw heta,
    abs_div,abs_mul,abs_mul,abs_of_pos (mul_pos hR (sq_pos_of_pos hw))]
  have ht:|Real.tanh (waistRadius w)|≤1:=
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).le
  calc
    _≤(|eta (waistTime w )| *C)/(R*w.im^2):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _≤|eta (waistTime w )| *|deriv radialCutoff (waistRadius w/R )| *1:=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _≤|eta (waistTime w )| *C:=by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (hder (waistRadius w/R)) (abs_nonneg _)
    _=_:=by ring

/-- The genuinely weighted Euclidean field is still zero at every waist
point, independently of the radial/period tests. -/
theorem weighted_waist_zero (R:ℝ) (eta:ℝ → ℝ) (w:ℂ) (hx:w.re=0):
    waistCutoff R eta w • waistField w=0:=by
  rw [waistField_zero_on_waist w hx,smul_zero]

end WP.V5.Stage1.CylinderCalibration
