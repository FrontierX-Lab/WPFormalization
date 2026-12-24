import Papers.WP.Proof.Local.AngularRowAffine

/-! Exact regularized first and second moments on each angular row. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


def peakDifference (e : ℝ) (x : SpineType) (s : SpineStep) :=
  actualRegularizedLogSine e (peakPair s).1 - actualRegularizedLogSine e x

def continuingRatio (e : ℝ) (s : SpineStep) :=
  actualRegularizedPoissonRatio e (peakPair s).2

def tailEnergy (e : ℝ) (x : SpineType) :=
  (2 * ∫ t in (x : ℝ)..Real.pi,
    actualRegularizedPoissonNumerator e t * actualRegularizedCotangent e t) / H x

theorem continuous_regularizedLogSine {e : ℝ} (he : 0 < e) :
    Continuous (actualRegularizedLogSine e) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_actualRegularizedLogSine he t).continuousAt

theorem angular_row_moments (x : SpineType) {e : ℝ} (he : 0 < e) :
    ((∫ s, peakDifference e x s + continuingRatio e s ∂spineStepMeasure x) =
      actualRegularizedPoissonRatio e x) ∧
    ((∫ s, peakDifference e x s ^ 2 + 2 * peakDifference e x s * continuingRatio e s
      ∂spineStepMeasure x) = tailEnergy e x) := by
  have hI : Icc (x : ℝ) Real.pi ⊆ Ici (0 : ℝ) := fun _ ht => x.property.1.trans ht.1
  have hH (t : ℝ) (_ : t ∈ Icc (x : ℝ) Real.pi) : HasDerivAt H (deriv H t) t := by
    rw [(actual_H_hasDerivAt t).deriv]
    exact actual_H_hasDerivAt t
  have hG (t : ℝ) (ht : t ∈ Icc (x : ℝ) Real.pi) :
      HasDerivAt (actualRegularizedPoissonNumerator e)
        (deriv (actualRegularizedPoissonNumerator e) t) t := by
    have hd := actualRegularizedPoissonNumerator_hasDerivAt he (hI ht)
    rw [hd.deriv]
    exact hd
  obtain ⟨h₁,h₂⟩ := angularCorrector_interval_moments x.property.2.le hH hG
    (fun t _ => hasDerivAt_actualRegularizedLogSine he t)
    actual_H_deriv_continuous.continuousOn
    ((actualRegularizedPoissonNumerator_deriv_continuousOn he).mono hI)
    (continuous_actualRegularizedCotangent he).continuousOn
    actual_H_pi_zero (actualRegularizedPoissonNumerator_pi e)
  have hA : Continuous (fun t => actualRegularizedLogSine e t - actualRegularizedLogSine e x) :=
    (continuous_regularizedLogSine he).sub continuous_const
  constructor
  · have hh := angular_affine_row x he hA (continuous_const (y := (1 : ℝ)))
    simp only [one_mul,h₁] at hh
    exact hh
  · have hh := angular_affine_row x he (hA.pow 2) ((continuous_const (y := (2 : ℝ))).mul hA)
    simp only [Pi.pow_apply, Pi.mul_apply, h₂] at hh
    exact hh

end WP.V5.Brownian.BC.StationaryLabelPair
