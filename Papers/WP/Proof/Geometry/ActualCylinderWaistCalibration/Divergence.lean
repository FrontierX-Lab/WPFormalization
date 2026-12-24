import Papers.WP.Proof.Geometry.ActualCylinderWaistCalibration.Field
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.CylinderCalibration

/-- The physical hyperbolic vector field is y-squared times the Euclidean
GG field. This distinction is retained in every directional derivative. -/
def physicalWaistField (w:ℂ):ℂ:=w.im^2 • waistField w

/-- Exact directional differential of the squared radius. -/
theorem radiusSq_hasFDerivAt (w:ℂ):
    HasFDerivAt radiusSq ((2*w.re:ℝ) • Complex.reCLM+(2*w.im:ℝ) • Complex.imCLM) w:=by
  convert ((Complex.reCLM.hasFDerivAt (x:=w)).pow 2).add
    ((Complex.imCLM.hasFDerivAt (x:=w)).pow 2) using 1
  · rfl
  · simp

set_option linter.unusedSimpArgs false in
/-- The literal rational field has exact Poincare-density divergence. -/
theorem waistField_divergence (w:ℂ) (hw:0<w.im):
    (fderiv ℝ waistField w 1).re+(fderiv ℝ waistField w Complex.I).im=1/w.im^2:=by
  have hd:=radiusSq_hasFDerivAt w
  have hy:w.im≠0:=hw.ne'
  have hq:radiusSq w≠0:=(radiusSq_pos w hw).ne'
  have ha:=(Complex.reCLM.hasFDerivAt (x:=w)).mul
    ((hasDerivAt_inv hq).comp_hasFDerivAt w hd)
  have hb:=((Complex.reCLM.hasFDerivAt (x:=w)).pow 2).neg.mul
    ((hasDerivAt_inv (mul_ne_zero hy hq)).comp_hasFDerivAt w
      ((Complex.imCLM.hasFDerivAt (x:=w)).mul hd))
  have hv:=(ha.smul_const (1:ℂ)).add (hb.smul_const Complex.I)
  change HasFDerivAt waistField _ w at hv
  rw [hv.fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,Pi.mul_apply,Pi.neg_apply,neg_apply,smul_apply,Complex.reCLM_apply,
    Complex.imCLM_apply,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    smul_eq_mul,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,mul_one,zero_mul,one_mul,add_zero,zero_add,sub_zero,
    zero_sub,Complex.add_re,Complex.add_im]
  norm_num
  field_simp
  unfold radiusSq
  ring

/-- Actual compact weighting has the ordinary product divergence, with the
Euclidean GG field and density factor retained explicitly. -/
theorem weighted_waistField_divergence (chi:ℂ → ℝ) (w:ℂ)
    (hchi:DifferentiableAt ℝ chi w) (hw:0<w.im):
    (fderiv ℝ (fun z:ℂ=>chi z • waistField z) w 1).re+
      (fderiv ℝ (fun z:ℂ=>chi z • waistField z) w Complex.I).im=
      chi w/w.im^2+fderiv ℝ chi w (waistField w):=by
  have hv: DifferentiableAt ℝ waistField w:=(waistField_contDiffAt w hw).differentiableAt (by simp)
  have hh:=hchi.hasFDerivAt.smul hv.hasFDerivAt
  have hh1:HasFDerivAt (fun z:ℂ=>chi z • waistField z) _ w:=hh
  rw [hh1.fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im]
  have he:waistField w=(waistField w).re • (1:ℂ)+(waistField w).im • Complex.I:=by
    apply Complex.ext <;> simp
  conv_rhs => rw [he,ContinuousLinearMap.map_add,ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul]
  simp only [smul_eq_mul]
  have hd:=waistField_divergence w hw
  rw [div_eq_mul_inv] at hd ⊢
  linear_combination chi w * hd

end WP.V5.Stage1.CylinderCalibration
