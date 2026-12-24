import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDisk
open Set

/-- ONE fixed transition interval in the original physical cusp coordinate. -/
def transition (u:ℝ):ℝ:=Real.smoothTransition (u-1)

def logDensity (b u:ℝ):ℝ:=
  Real.log b-(1-transition u)*Real.log (1+b*u)-transition u*(2*Real.pi*u)

/-- Explicit positive conformal factor; it keeps the old metric near the
original horocycle and becomes an exact Euclidean disk metric at the center. -/
def density (b u:ℝ):ℝ:=Real.exp (logDensity b u)

lemma transition_zero {u:ℝ} (hu:u≤1):transition u=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma transition_one {u:ℝ} (hu:2≤u):transition u=1:=by
  apply Real.smoothTransition.one_of_one_le
  linarith

lemma transition_smooth:ContDiff ℝ (⊤:ℕ∞) transition:=by
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma density_positive (b u:ℝ):0<density b u:=Real.exp_pos _

lemma logDensity_smooth_at (b u:ℝ) (hu:1+b*u≠0):
    ContDiffAt ℝ (⊤:ℕ∞) (logDensity b) u:=by
  exact contDiffAt_const.sub
    ((contDiffAt_const.sub transition_smooth.contDiffAt).mul
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).log hu)) |>.sub
        (transition_smooth.contDiffAt.mul
          (contDiffAt_const.mul contDiffAt_id))

lemma density_smooth_at (b u:ℝ) (hu:1+b*u≠0):
    ContDiffAt ℝ (⊤:ℕ∞) (density b) u:=
  (logDensity_smooth_at b u hu).exp

lemma density_eq_old {b u:ℝ} (hb:0<b) (hu:u≤1) (hp:0<1+b*u):
    density b u=b/(1+b*u):=by
  simp only [density,logDensity,transition_zero hu,sub_zero,zero_mul,one_mul]
  rw [Real.exp_sub,Real.exp_log hb,Real.exp_log hp]

lemma density_eq_flat {b u:ℝ} (hb:0<b) (hu:2≤u):
    density b u=b*Real.exp (-2*Real.pi*u):=by
  simp only [density,logDensity,transition_one hu,sub_self,zero_mul,sub_zero,one_mul]
  rw [Real.exp_sub,Real.exp_log hb,div_eq_mul_inv,←Real.exp_neg]
  congr 2
  ring

/-- The full fixed exterior annulus is unchanged, including the outer
horocycle of length 2b; no boundary trace is moved to a different metric. -/
lemma density_old_on_buffer {b u:ℝ} (hb:0<b)
    (hu:-(1/(2*b))≤u) (hu1:u≤1):density b u=b/(1+b*u):=by
  apply density_eq_old hb hu1
  have he: b*(1/(2*b))=1/2:=by field_simp
  have hh:=mul_le_mul_of_nonneg_left hu hb.le
  nlinarith

/-- Exact cancellation with the polar Jacobian at the filled center:
the transformed metric is the constant b²/(4*pi²), not merely comparable. -/
lemma flat_polar_metric {b u:ℝ} (hb:0<b) (hu:2≤u):
    (density b u)^2/((2*Real.pi)^2*(Real.exp (-2*Real.pi*u))^2)=
      b^2/(2*Real.pi)^2:=by
  rw [density_eq_flat hb hu]
  have hp:Real.exp (-2*Real.pi*u)≠0:=Real.exp_ne_zero _
  field_simp

end WP.V5.Spectral.CuspDisk
