import Papers.WP.Proof.Spectral.Huang.Mean.ActualCorrectionQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof Set MeasureTheory Polynomial

/-- The open multiplier domain. Local finiteness is asserted here, rather
than at the excluded boundary x=1, where the measure may have infinite mass. -/
abbrev AboveOne := {x : ℝ // 1 < x}

def ExceptionalTest (ξ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Ioi 1

def JetBound (m : ℕ) (a : ℝ) (φ : ℝ → ℝ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ j : ℕ, j ≤ m → ∀ x ∈ Icc 0 a, |iteratedDeriv j φ x| ≤ Z

/-- Only the independent finite-order classical extension of the ORIGINAL
first coefficient on polynomial tests. No quadratic identity, critical mean,
model identification or statistical conclusion is a field. The source order
is exactly 2D₀+2 for a coefficient-bound exponent D₀≥1. -/
structure SourceWeightedExtension {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) where
  exponent : ℕ
  exponent_pos : 1 ≤ exponent
  normConstant : ℝ
  normConstant_nonneg : 0 ≤ normConstant
  functional : ℕ → (ℝ → ℝ) → ℝ
  polynomial : ∀ (n : ℕ), 1 ≤ n → ∀ p : Polynomial ℝ,
    functional n (fun x => p.eval x) =
      originalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))
  continuity : ∀ (n : ℕ), 1 ≤ n → ∀ (φ χ : ℝ → ℝ) (Z : ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) χ →
    JetBound (2*exponent+2) (huangMultiplierA b) (fun x => φ x-χ x) Z →
    |functional n φ-functional n χ| ≤ normConstant*(n+1:ℝ)^2*Z

namespace SourceWeightedExtension
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}
  (d : SourceWeightedExtension G H A b)

def order : ℕ := 2*d.exponent+2

def W0 (φ : ℝ → ℝ) : ℝ := 3*d.functional 1 φ-3*d.functional 2 φ+d.functional 3 φ
def W1 (φ : ℝ → ℝ) : ℝ := 3*d.functional 2 φ-2*d.functional 1 φ-d.functional 3 φ
def W2 (φ : ℝ → ℝ) : ℝ := d.functional 3 φ-2*d.functional 2 φ+d.functional 1 φ

end SourceWeightedExtension

/-- The precise ordinary positive Radon representation on the open multiplier
domain. The support includes x=a and therefore allows an endpoint atom. No
claim about funnel energies or absence of this atom is made here. -/
structure ExceptionalMeasureRepresentation {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (d : SourceWeightedExtension G H A b) where
  eta : Measure AboveOne
  locallyFinite : IsLocallyFiniteMeasure eta
  regular : Measure.Regular eta
  supported : eta {x | huangMultiplierA b < x.val} = 0
  weighted : ∀ ξ : ℝ → ℝ, ExceptionalTest ξ →
    Integrable (fun x : AboveOne => x.val*ξ x.val) eta ∧
      d.W2 ξ = ∫ x : AboveOne, x.val*ξ x.val ∂eta

end WP.V5.Spectral.CriticalMeanProof
