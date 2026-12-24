import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The normalized argument drift is periodic and independent of logarithm lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


def drift (H : ℝ → ℂ) (s : ℝ) := (H s - H 0).im / (2 * Real.pi) - s

def correction (H : ℝ → ℂ) (k : ℝ) := (∫ s in (0 : ℝ)..k, drift H s) / k

variable {H G : ℝ → ℂ} {k l : ℝ}

theorem continuous_drift (hc : Continuous H) : Continuous (drift H) :=
  ((Complex.continuous_im.comp (hc.sub continuous_const)).div_const _).sub continuous_id

theorem periodic_drift (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω) :
    Periodic (drift H) k := by
  intro a
  simp only [drift,hp,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

theorem drift_congr (hc : Continuous H) (hd : Continuous G)
    (he : ∀ a, Complex.exp (H a) = Complex.exp (G a)) : drift H = drift G := by
  have hm : (fun z => H z - H 0) = fun z => G z - G 0 := by
    refine same_lift Complex.isCoveringMapOn_exp Complex.continuous_exp
      (hc.sub continuous_const) (hd.sub continuous_const) ?_ ?_ ?_
    · exact fun _ => Complex.exp_ne_zero _
    · intro z
      simp only [Complex.exp_sub,he]
    simp
  exact funext fun z => by unfold drift; rw [congrFun hm z]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
