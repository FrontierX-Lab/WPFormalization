import Papers.WP.Proof.Spectral.Huang.Mean.WeightedCorrectionTransport

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanSource
open WP.External CriticalMeanProof MeasureTheory Polynomial Set

/-- Ordinary fixed-n weighted-distribution characterization, entirely in terms
of the INDEPENDENT actual inverse-genus κ. No chosen original coefficient or
classically selected measure occurs in this TYPE. All fields are independent
Huang6.10 data; no critical expected mean or limiting law is a field. -/
structure ActualWeightedExtension {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) where
  exponent : ℕ
  exponent_pos : 1 ≤ exponent
  normConstant : ℝ
  normConstant_nonneg : 0 ≤ normConstant
  functional : ℕ → (ℝ → ℝ) → ℝ
  polynomial : ∀ (n : ℕ), 1 ≤ n → ∀ p : Polynomial ℝ,
    functional n (fun x=>p.eval x) =
      huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))
  continuity : ∀ (n : ℕ), 1 ≤ n → ∀ (φ χ : ℝ → ℝ) (Z : ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) χ →
    JetBound (2*exponent+2) (huangMultiplierA b) (fun x=>φ x-χ x) Z →
    |functional n φ-functional n χ| ≤ normConstant*(n+1:ℝ)^2*Z

/-- Ordinary positive Radon realization of the EXACT fixed-n characterization.
The polynomial moments and finite jet bound fix the smooth distribution;
the second-difference pairing fixes eta on(1,∞). Thus this is not an arbitrary
eta supplied to fit a desired limit. Endpoint mass at a is permitted. -/
structure ActualExceptionalRealization {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) where
  extension : ActualWeightedExtension G H A b
  eta : Measure AboveOne
  locallyFinite : IsLocallyFiniteMeasure eta
  regular : Measure.Regular eta
  supported : eta {x | huangMultiplierA b < x.val}=0
  weighted : ∀ ξ : ℝ → ℝ,ExceptionalTest ξ →
    Integrable (fun x : AboveOne=>x.val*ξ x.val) eta ∧
      extension.functional 3 ξ-2*extension.functional 2 ξ+extension.functional 1 ξ=
        ∫ x : AboveOne,x.val*ξ x.val ∂eta

namespace ActualWeightedExtension
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}

/-- INTERNAL proof adapter. Its old codomain includes ORIGINAL chosen
coefficients, so it is not a native source-facing association statement. -/
def toSource (E : ActualWeightedExtension G H A b) : SourceWeightedExtension G H A b where
  exponent := E.exponent
  exponent_pos := E.exponent_pos
  normConstant := E.normConstant
  normConstant_nonneg := E.normConstant_nonneg
  functional := E.functional
  polynomial := by
    intro n hn p
    exact (E.polynomial n hn p).trans (original_polynomial_eq_actual G H A b n p).symm
  continuity := E.continuity

end ActualWeightedExtension

namespace ActualExceptionalRealization
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}

/-- INTERNAL proof adapter only; the actual measure value is unchanged. -/
def toSource (V : ActualExceptionalRealization G H A b) :
    ExceptionalMeasureRepresentation V.extension.toSource where
  eta := V.eta
  locallyFinite := V.locallyFinite
  regular := V.regular
  supported := V.supported
  weighted := V.weighted

/-- Real-line zero-extension of the supplied canonically characterized Radon
measure. It is not assumed locally finite at the excluded boundary1. -/
def measureOnReal (V : ActualExceptionalRealization G H A b) : Measure ℝ :=
  Measure.map (fun x : AboveOne=>x.val) V.eta

lemma integral_measureOnReal (V : ActualExceptionalRealization G H A b)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ x,ψ x ∂V.measureOnReal)=(∫ x : AboveOne,ψ x.val ∂V.eta) :=
  integral_map measurable_subtype_coe.aemeasurable hψ.measurable.aestronglyMeasurable

end ActualExceptionalRealization

end WP.V5.Spectral.CriticalMeanSource
