import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.CylinderCalibration

/-- Literal squared radius in the SAME complex coordinate. -/
def radiusSq (w:ℂ):ℝ:=w.re^2+w.im^2

/-- Euclidean calibration field for the hyperbolic boundary-cylinder.
Its divergence is the actual Poincare density and it vanishes on the waist. -/
def waistField (w:ℂ):ℂ:=
  (w.re/radiusSq w:ℝ) • (1:ℂ)+(-w.re^2/(w.im*radiusSq w):ℝ) • Complex.I

theorem radiusSq_pos (w:ℂ) (hw:0<w.im):0<radiusSq w:=by
  unfold radiusSq
  positivity

theorem waistField_re (w:ℂ):(waistField w).re=w.re/radiusSq w:=by
  simp only [waistField,Complex.add_re,Complex.smul_re,Complex.one_re,Complex.I_re,smul_eq_mul,mul_one,mul_zero,add_zero]

theorem waistField_im (w:ℂ):(waistField w).im= -w.re^2/(w.im*radiusSq w):=by
  simp only [waistField,Complex.add_im,Complex.smul_im,Complex.one_im,Complex.I_im,smul_eq_mul,mul_one,mul_zero,zero_add]

/-- No boundary flux premise is introduced: the field is literally zero
at every physical point of the normalized vertical waist. -/
theorem waistField_zero_on_waist (w:ℂ) (hx:w.re=0):waistField w=0:=by
  simp [waistField,hx]

/-- Exact norm-square, proved before any use of this calibration. -/
theorem waistField_norm_sq (w:ℂ) (hw:0<w.im):
    ‖waistField w‖^2=w.re^2/(w.im^2*radiusSq w):=by
  rw [Complex.sq_norm,Complex.normSq_apply,waistField_re,waistField_im]
  have hy:w.im≠0:=hw.ne'
  have hd:radiusSq w≠0:=(radiusSq_pos w hw).ne'
  field_simp
  unfold radiusSq
  ring

/-- Hyperbolic dual norm at most one, in the ORIGINAL coordinate metric.
This is a genuine inequality, not a prescribed norm field. -/
theorem waistField_norm_le_reciprocal_height (w:ℂ) (hw:0<w.im):
    ‖waistField w‖≤1/w.im:=by
  have hs:‖waistField w‖^2≤(1/w.im)^2:=by
    rw [waistField_norm_sq w hw]
    have hd:=radiusSq_pos w hw
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hw) hd)).mpr
    field_simp
    dsimp [radiusSq]
    nlinarith [sq_nonneg w.im]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

/-- Smoothness away from the real axis is rational smoothness; no model
homeomorphism is used as a differential or metric identification. -/
theorem waistField_contDiffAt (w:ℂ) (hw:0<w.im):
    ContDiffAt ℝ (⊤:ℕ∞) waistField w:=by
  have hd:ContDiffAt ℝ (⊤:ℕ∞) radiusSq w:=by
    unfold radiusSq
    exact (Complex.reCLM.contDiff.contDiffAt.pow 2).add (Complex.imCLM.contDiff.contDiffAt.pow 2)
  exact ((Complex.reCLM.contDiff.contDiffAt.div hd (radiusSq_pos w hw).ne').smul contDiffAt_const).add
    (((Complex.reCLM.contDiff.contDiffAt.pow 2).neg.div
      (Complex.imCLM.contDiff.contDiffAt.mul hd) (mul_ne_zero hw.ne' (radiusSq_pos w hw).ne')).smul
      contDiffAt_const)

end WP.V5.Stage1.CylinderCalibration
