import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorTransform

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- The second mirror coordinate computed from an actual theta branch and the
derivative of its actual recovered Painlevé function. -/
def fromPainleveXi (t : ℂ → ℂ) (z : ℂ) : ℂ :=
  recoverXi z (t z) (deriv (toPainleve t) z)

theorem fromPainleveXi_analytic {t : ℂ → ℂ} {z : ℂ}
    (ht : AnalyticAt ℂ t z) (ht₀ : t z ≠ 0) : AnalyticAt ℂ (fromPainleveXi t) z := by
  have hu := toPainleve_analytic ht ht₀
  unfold fromPainleveXi recoverXi
  exact (((hu.deriv.add (analyticAt_const.mul (ht.zpow ht₀))).sub
    ((analyticAt_const.mul analyticAt_id).mul ht)).sub
      (analyticAt_const.mul (ht.pow 2))).div (ht.pow 3) (pow_ne_zero 3 ht₀)

theorem fromPainleveXi_velocity {t : ℂ → ℂ} {z : ℂ} (ht₀ : t z ≠ 0) :
    velocity z (t z) (fromPainleveXi t z) = deriv (toPainleve t) z :=
  velocity_recoverXi z (t z) (deriv (toPainleve t) z) ht₀

/-- Conversely, when theta is an actual analytic nonzero branch and its inverse
square solves PI, the computed second coordinate satisfies the regular polynomial
system. No independent mirror equation is assumed. -/
theorem inverse_satisfies_mirror {t : ℂ → ℂ} {z : ℂ}
    (ht : AnalyticAt ℂ t z) (ht₀ : t z ≠ 0)
    (hode : deriv (deriv (toPainleve t)) z = 6 * toPainleve t z ^ 2 - 6 * z) :
    HasDerivAt t (thetaField z (t z) (fromPainleveXi t z)) z ∧
    HasDerivAt (fromPainleveXi t) (xiField z (t z) (fromPainleveXi t z)) z := by
  have hd := (hasDerivAt_zpow (-2 : ℤ) (t z) (Or.inl ht₀)).comp z ht.differentiableAt.hasDerivAt
  norm_num only [Int.cast_neg, Int.cast_ofNat, show (-2 : ℤ) - 1 = -3 by omega] at hd
  change HasDerivAt (toPainleve t) (-2 * t z ^ (-3 : ℤ) * deriv t z) z at hd
  have hv : -2 * t z ^ (-3 : ℤ) * deriv t z = velocity z (t z) (fromPainleveXi t z) := by
    rw [fromPainleveXi_velocity ht₀]
    symm
    exact hd.deriv
  have hcoef : (-2 : ℂ) * t z ^ (-3 : ℤ) ≠ 0 :=
    mul_ne_zero (by norm_num) (zpow_ne_zero _ ht₀)
  have htfield : deriv t z = thetaField z (t z) (fromPainleveXi t z) :=
    mul_left_cancel₀ hcoef (hv.trans (velocity_thetaField _ _ _ ht₀).symm)
  have hq := fromPainleveXi_analytic ht ht₀
  have heq : deriv (toPainleve t) =ᶠ[𝓝 z]
      fun w => velocity w (t w) (fromPainleveXi t w) := by
    filter_upwards [ht.continuousAt.eventually_ne ht₀] with w hw
    exact (fromPainleveXi_velocity hw).symm
  have hcalc := (hasDerivAt_velocity ht.differentiableAt.hasDerivAt
    hq.differentiableAt.hasDerivAt ht₀).deriv
  rw [← heq.deriv_eq, hode, htfield] at hcalc
  have hcancel : t z ^ 3 * deriv (fromPainleveXi t) z =
      t z ^ 3 * xiField z (t z) (fromPainleveXi t z) := by
    have hp := velocity_differential z (t z) (fromPainleveXi t z) ht₀
    dsimp only [toPainleve] at hcalc
    linear_combination -hcalc - hp
  have hqfield := mul_left_cancel₀ (pow_ne_zero 3 ht₀) hcancel
  constructor
  · rw [← htfield]
    exact ht.differentiableAt.hasDerivAt
  · rw [← hqfield]
    exact hq.differentiableAt.hasDerivAt

end WP.Analysis.PainleveMirror
