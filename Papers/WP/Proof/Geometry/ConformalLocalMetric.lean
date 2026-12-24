import Papers.WP.Proof.Geometry.ConformalHyperplaneConnection
import Papers.WP.Proof.Geometry.HyperplaneConnectionMetric

noncomputable section
open scoped ContDiff ComplexConjugate

namespace WP.Geometry.ConformalChern
open FubiniStudy

def conformalFramePairing (φ : ℂ → ℝ) (z u v : ℂ) : ℂ :=
  Real.exp (φ z) • framePairing z u v

def conformalLocalDerivative (φ : ℂ → ℝ) (s : ℂ → ℂ) (z v : ℂ) : ℂ :=
  localCovariantDerivative s z v + partialDifferential φ z v * s z

theorem conformalLocalDerivative_metric (φ : ℂ → ℝ) (s t : ℂ → ℂ) (z v : ℂ)
    (hφ : DifferentiableAt ℝ φ z) (hs : DifferentiableAt ℝ s z)
    (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun w => conformalFramePairing φ w (s w) (t w)) z v =
      conformalFramePairing φ z (conformalLocalDerivative φ s z v) (t z) +
      conformalFramePairing φ z (s z) (conformalLocalDerivative φ t z v) := by
  have hp : DifferentiableAt ℝ (fun w => framePairing w (s w) (t w)) z := by
    exact ((Complex.conjCLE.differentiableAt.comp z hs).mul ht).mul
      (Complex.ofRealCLM.differentiableAt.comp z (frameWeight_hasFDerivAt z).differentiableAt)
  have hh := hφ.hasFDerivAt.exp.smul hp.hasFDerivAt
  have hh' : HasFDerivAt (fun w => Real.exp (φ w) • framePairing w (s w) (t w))
      (Real.exp (φ z) • fderiv ℝ (fun w => framePairing w (s w) (t w)) z +
        (Real.exp (φ z) • fderiv ℝ φ z).smulRight (framePairing z (s z) (t z))) z := by
    convert hh using 1
  change fderiv ℝ (fun w => Real.exp (φ w) • framePairing w (s w) (t w)) z v = _
  rw [hh'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [localCovariantDerivative_metric s t z v hs ht]
  have hpartial := complexPart_real_sum (fderiv ℝ φ z) v
  change conj (partialDifferential φ z v) + partialDifferential φ z v =
    (fderiv ℝ φ z v : ℂ) at hpartial
  simp only [conformalFramePairing, conformalLocalDerivative, framePairing,
    Complex.real_smul, map_add, map_mul, smul_eq_mul, Complex.ofReal_mul]
  rw [← hpartial]
  ring

end WP.Geometry.ConformalChern
