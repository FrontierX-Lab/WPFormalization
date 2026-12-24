import Papers.WP.Proof.Geometry.ActualCylinderWaistCalibration.Divergence
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.CylinderCalibration

def waistTime (w:ℂ):ℝ:=Real.log (radiusSq w)/2

def waistRadius (w:ℂ):ℝ:=Real.arsinh (w.re/w.im)

theorem waistTime_contDiffAt (w:ℂ) (hw:0<w.im):
    ContDiffAt ℝ (⊤:ℕ∞) waistTime w:=by
  have hd:ContDiffAt ℝ (⊤:ℕ∞) radiusSq w:=
    (Complex.reCLM.contDiff.contDiffAt.pow 2).add (Complex.imCLM.contDiff.contDiffAt.pow 2)
  exact (hd.log (radiusSq_pos w hw).ne').div_const 2

theorem waistRadius_contDiffAt (w:ℂ) (hw:0<w.im):
    ContDiffAt ℝ (⊤:ℕ∞) waistRadius w:=
  (Complex.reCLM.contDiff.contDiffAt.div Complex.imCLM.contDiff.contDiffAt hw.ne').arsinh

/-- The physical field has no component in the period coordinate. The
same identity for the Euclidean field will follow by explicit y² scaling. -/
theorem waistTime_physical_direction (w:ℂ) (hw:0<w.im):
    fderiv ℝ waistTime w (physicalWaistField w)=0:=by
  have ht:=((Real.hasDerivAt_log (radiusSq_pos w hw).ne').comp_hasFDerivAt w
    (radiusSq_hasFDerivAt w)).mul_const (2:ℝ)⁻¹
  change HasFDerivAt waistTime _ w at ht
  rw [ht.fderiv]
  simp only [smul_apply,
    add_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul,
    physicalWaistField,Complex.smul_re,Complex.smul_im,waistField_re,waistField_im]
  field_simp [hw.ne', (radiusSq_pos w hw).ne']
  ring

/-- EXACT radial speed of the PHYSICAL field, not the unscaled GG field. -/
theorem waistRadius_physical_direction (w:ℂ) (hw:0<w.im):
    fderiv ℝ waistRadius w (physicalWaistField w)=Real.tanh (waistRadius w):=by
  have hr:=((Complex.reCLM.hasFDerivAt (x:=w)).mul
    ((hasDerivAt_inv hw.ne').comp_hasFDerivAt w Complex.imCLM.hasFDerivAt)).arsinh
  change HasFDerivAt waistRadius _ w at hr
  rw [hr.fderiv,waistRadius,Real.tanh_arsinh]
  simp only [smul_apply,sub_apply,add_apply,neg_apply,Pi.mul_apply,Function.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul,physicalWaistField,
    Complex.smul_re,Complex.smul_im,waistField_re,waistField_im]
  have hy:w.im≠0:=hw.ne'
  have hd:radiusSq w≠0:=(radiusSq_pos w hw).ne'
  field_simp
  unfold radiusSq
  ring

/-- Scaling is part of the theorem: Dr(V)=tanh(r)/y². Omitting y² would
be false at small heights and is not used by any cutoff estimate. -/
theorem waistRadius_euclidean_direction (w:ℂ) (hw:0<w.im):
    fderiv ℝ waistRadius w (waistField w)=Real.tanh (waistRadius w)/w.im^2:=by
  have h:=waistRadius_physical_direction w hw
  change fderiv ℝ waistRadius w ((w.im^2:ℝ) • waistField w)=_ at h
  rw [ContinuousLinearMap.map_smul] at h
  apply (eq_div_iff (sq_pos_of_pos hw).ne').mpr
  simpa only [smul_eq_mul,mul_comm] using h

/-- The cancellation in the period coordinate holds for the actual
Euclidean density-weighted field as well. -/
theorem waistTime_euclidean_direction (w:ℂ) (hw:0<w.im):
    fderiv ℝ waistTime w (waistField w)=0:=by
  have h:=waistTime_physical_direction w hw
  change fderiv ℝ waistTime w ((w.im^2:ℝ) • waistField w)=_ at h
  rw [ContinuousLinearMap.map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sq_pos_of_pos hw).ne'

/-- Unit hyperbolic radial speed belongs to F, not the density-weighted V. -/
theorem waistRadius_physical_direction_abs_le (w:ℂ) (hw:0<w.im):
    |fderiv ℝ waistRadius w (physicalWaistField w)|≤1:=by
  rw [waistRadius_physical_direction w hw]
  exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).le

/-- Correct density-scaled bound for the Euclidean GG field. -/
theorem waistRadius_euclidean_direction_abs_le (w:ℂ) (hw:0<w.im):
    |fderiv ℝ waistRadius w (waistField w)|≤1/w.im^2:=by
  rw [waistRadius_euclidean_direction w hw,abs_div,abs_of_pos (sq_pos_of_pos hw)]
  exact div_le_div_of_nonneg_right
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).le (sq_nonneg _)

end WP.V5.Stage1.CylinderCalibration
