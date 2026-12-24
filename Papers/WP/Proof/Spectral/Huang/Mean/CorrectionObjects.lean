import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialFixedData
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalCountArithmetic
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTraceExpectation
import Papers.WP.Proof.Spectral.Huang.Detector.DetectorScalarAlgebra
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof

/-- The literal first inverse-genus coefficient of the SAME actual orbital
expectation already used by the complete critical trace/count proofs. -/
def firstCorrection {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (n : ℕ) (f : ℝ → ℝ) : ℝ := huangCanonicalCoefficients G H A 1 n f

/-- These fixed functionals are explicit interpolation expressions in actual
coefficients, not witnesses selected from a quadratic or mean theorem. -/
def correctionW0 {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (f : ℝ → ℝ) : ℝ :=
  3 * firstCorrection G H A 1 f - 3 * firstCorrection G H A 2 f + firstCorrection G H A 3 f

def correctionW1 {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (f : ℝ → ℝ) : ℝ :=
  3 * firstCorrection G H A 2 f - 2 * firstCorrection G H A 1 f - firstCorrection G H A 3 f

def correctionW2 {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (f : ℝ → ℝ) : ℝ :=
  firstCorrection G H A 3 f - 2 * firstCorrection G H A 2 f + firstCorrection G H A 1 f

end WP.V5.Spectral.CriticalMeanProof
