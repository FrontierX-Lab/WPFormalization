import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets

/-! Exact actual nonnegative-waist objects for independent source review.
NO inhabitant, result field, admitted theorem or spectral list is supplied. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Spectral.ModelZeta WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Set
open scoped MatrixGroups UpperHalfPlane NNReal
local instance instDecidable_wPFormalization : (p : Prop) → Decidable p := Classical.propDecidable

/-- Includes the literal zero-waist A2/B2 group; it does not use a positive
waist subtype to hide the third-cusp endpoint. -/
def sourceGroup (s : ℝ≥0) : Subgroup SL(2, ℝ) :=
  twoParabolicSLGroup (2 * Real.cosh ((s : ℝ) / 4))

/-- Normal certificates for the SAME fixed closed differential graph at
every parameter including0. None asserts an eigenvalue, zeta/limit bound,
zero-mode deletion or geometric family isomorphism. Existence is NOT claimed. -/
structure NormalSourceFamily : Prop where
  [discrete : ∀ s : ℝ≥0, DiscreteTopology (sourceGroup s)]
  [free : ∀ s : ℝ≥0, IsCancelSMul (sourceGroup s) ℍ]
  graph : ∀ s : ℝ≥0, PartialSpectral.GraphSingleValued
    (ActualOperator.closedDifferentialGraph (sourceGroup s))

def actualEulerProduct (s : ℝ≥0) (z : ℂ) : ℂ :=
  ∏' a : Classes.Primitive (sourceGroup s),
    ∏' j : ℕ, (1 - Complex.exp (-((z + (j : ℂ)) *
      (Classes.length (sourceGroup s) a : ℂ)))) ^ 2

/-- Exactly Schulze's zero-length extension1. The positive factor remains
the squared oriented waist Euler product, not its naive value at zero. -/
def sourceEdgeFactor (s : ℝ≥0) (z : ℂ) : ℂ :=
  if s = 0 then 1 else waistFactor (s : ℝ) z

/-- Z0 is forced by the SAME actual zero-waist primitive Euler product,
just as every positive Zs is. No free endpoint analytic function is allowed. -/
def ActualContinuation (Z : ℝ≥0 → ℂ → ℂ) : Prop :=
  ∀ s : ℝ≥0, AnalyticOnNhd ℂ (Z s) (rightHalfPlane (1 / 2)) ∧
    ∀ z ∈ rightHalfPlane 1, Z s z = actualEulerProduct s z

def fullSmallSpectralPolynomial (F : NormalSourceFamily) (s : ℝ≥0) (z : ℂ) : ℂ :=
  let := F.discrete s
  let := F.free s
  let Op := ActualOperator.laplacian (sourceGroup s) (F.graph s)
  ∏ᶠ t : ℝ, if PartialSpectral.IsEigenvalue Op t ∧ t < 1 / 4 then
    ((t : ℂ) - z * (1 - z)) ^ Module.finrank ℂ (PartialSpectral.eigenspace Op t) else 1

/-- The totalized finprod/finrank do not stand in for these conclusions.
ZERO and residual L2 eigenfunctions are included. The threshold is strictly
t<1/4, as in the source, so no embedded eigenvalue at/above1/4 is claimed. -/
def fullSmallSpectrumFinite (F : NormalSourceFamily) : Prop :=
  ∀ s : ℝ≥0,
    let := F.discrete s
    let := F.free s
    let Op := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    Set.Finite {t : ℝ | PartialSpectral.IsEigenvalue Op t ∧ t < 1 / 4} ∧
      ∀ t : ℝ, PartialSpectral.IsEigenvalue Op t → t < 1 / 4 →
        FiniteDimensional ℂ (PartialSpectral.eigenspace Op t)

end WP.V5.Spectral.SchulzeExact
