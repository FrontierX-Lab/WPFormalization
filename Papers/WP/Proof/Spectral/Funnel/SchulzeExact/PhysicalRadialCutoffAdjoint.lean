import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The first-order original radial commutator is skew under the physical
area integral. Its derivative can therefore be moved onto the separated
original Green kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- The radial first-order cutoff expression with coefficient equal to
the physical inverse metric times the radial cutoff derivative. -/
def physicalRadialCutoffDifferential (b : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((deriv b x : ℝ) : ℂ) * u x + 2 * (b x : ℂ) * deriv u x

/-- There is no boundary term for the actual radial coefficient,
whose support is the compact transition band. -/
theorem physical_radial_cutoff_differential_skew_integral
    (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) (hbK : HasCompactSupport b)
    (u v : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫ x, star (physicalRadialCutoffDifferential b v x) * u x) =
      -(∫ x, star (v x) * physicalRadialCutoffDifferential b u x) := by
  let B (x : ℝ) : ℂ := b x
  let P (x : ℝ) := 2 * B x * star (v x) * u x
  let S (x : ℝ) := star (physicalRadialCutoffDifferential b v x) * u x
  let T (x : ℝ) := star (v x) * physicalRadialCutoffDifferential b u x
  have hB : Continuous B := Complex.continuous_ofReal.comp hb.continuous
  have hBK : HasCompactSupport B := hbK.comp_left (map_zero Complex.ofRealHom)
  have hBd : Continuous (fun x : ℝ => ((deriv b x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hb.continuous_deriv (by norm_num))
  have hBdK : HasCompactSupport (fun x : ℝ => ((deriv b x : ℝ) : ℂ)) :=
    hbK.deriv.comp_left (map_zero Complex.ofRealHom)
  have hPK : HasCompactSupport P := (((hBK.mul_left).mul_right).mul_right)
  have hPC : Continuous P := ((continuous_const.mul hB).mul hv.continuous.star).mul hu.continuous
  have hDC (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) : Continuous (physicalRadialCutoffDifferential b f) :=
    (hBd.mul hf.continuous).add ((continuous_const.mul hB).mul (hf.continuous_deriv (by norm_num)))
  have hDK (f : ℝ → ℂ) : HasCompactSupport (physicalRadialCutoffDifferential b f) :=
    (hBdK.mul_right).add ((hBK.mul_left).mul_right)
  have hvK : HasCompactSupport (fun x => star (physicalRadialCutoffDifferential b v x)) :=
    (hDK v).comp_left (star_zero ℂ)
  have hS : Integrable S := (((hDC v hv).star).mul hu.continuous).integrable_of_hasCompactSupport
    hvK.mul_right
  have hT : Integrable T := (hv.continuous.star.mul (hDC u hu)).integrable_of_hasCompactSupport
    ((hDK u).mul_left)
  have hD (x : ℝ) : HasDerivAt P (S x + T x) x := by
    have hbD := (hb.differentiable (by norm_num) x).hasDerivAt
    have hvD := (hv.differentiable (by norm_num) x).hasDerivAt.star
    have huD := (hu.differentiable (by norm_num) x).hasDerivAt
    have hBD : HasDerivAt B ((deriv b x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hbD
    convert (((hBD.const_mul 2).mul hvD).mul huD) using 1
    dsimp only [S,T,B,physicalRadialCutoffDifferential]
    simp only [star_add, star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal, Pi.mul_apply]
    ring
  have hZero := integral_eq_zero_of_hasDerivAt_of_integrable hD (hS.add hT)
    (hPC.integrable_of_hasCompactSupport hPK)
  rw [integral_add hS hT] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

end WP.V5.Spectral.SchulzeExact
