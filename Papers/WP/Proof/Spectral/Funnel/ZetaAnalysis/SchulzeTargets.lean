import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets
import Mathlib.Algebra.BigOperators.Finprod

/-! TYPE-only proposal. There is deliberately no theorem asserting either
proposition and no inhabitant/sorry/eta or uniformity field. The primary
Schulze theorem uses its geometric assembly; applicability to the literal
matrix family is recorded as a separate OWN obligation in SCOPE.md. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeProposal
open WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Set Complex
open scoped UpperHalfPlane MatrixGroups
local instance instDecidable_wPFormalization : (p : Prop) → Decidable p := Classical.propDecidable

/-- Schulze's literal zero-length extension is ONE, unlike the positive-length
Euler product evaluated naively at length zero. The square counts the two
oriented geodesic classes of each unoriented waist. -/
def sourceEdgeFactor (length : ℝ) (z : ℂ) : ℂ :=
  if length=0 then 1 else waistFactor length z

/-- One vertex, no proper edge, three individually labelled phantom ends.
The all-zero endpoint is the thrice-punctured non-elementary component plus
THREE isolated elementary parabolic components, not the positive-waist model. -/
def phantomLengths (s : ℝ) (i : Fin 3) : ℝ := if i=2 then s else 0

def sourceThreePhantomFactor (s : ℝ) (z : ℂ) : ℂ :=
  ∏ i : Fin 3, sourceEdgeFactor (phantomLengths s i) z

/-- Every actual L2 eigenvalue below 1/4 is retained, including ZERO. No beta,
chosen eigenvalue list, positive-only point measure, residual exclusion or
paper-specific spectral assertion is present in this definition. Finite
support and finite-dimensionality are separate parts of the proposed
classical conclusion; a total finprod never serves as their substitute. -/
def actualSmallSpectralPolynomial (F : ActualFunnelFamily) (s : Waist) (z : ℂ) : ℂ :=
  let := F.discrete s
  let := F.free s
  let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
  ∏ᶠ t : ℝ, if PartialSpectral.IsEigenvalue Op t ∧ t<1/4 then
    ((t:ℂ)-z*(1-z)) ^ Module.finrank ℂ (PartialSpectral.eigenspace Op t) else 1

/-- Actual small-spectrum finiteness, rather than an arbitrary list or
assumption that a totalized product has its source meaning. -/
def actualSmallSpectrumFinite (F : ActualFunnelFamily) : Prop :=
  ∀s:Waist,
    let := F.discrete s
    let := F.free s
    let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
    Set.Finite {t:ℝ | PartialSpectral.IsEigenvalue Op t ∧ t<1/4} ∧
      ∀t:ℝ,PartialSpectral.IsEigenvalue Op t → t<1/4 →
        FiniteDimensional ℂ (PartialSpectral.eigenspace Op t)

/-- PROPOSED classical-specialization TYPE, not yet an approved leaf. Its
native family is fixed, its Z is forced by the literal squared primitive
Euler product, and N is the FULL actual small-spectrum polynomial. The
source assembly -> actual-family identification is NOT supplied by a field
or by the discrete/free/closed-graph certificates alone.

The regularizer is a genuine holomorphic extension with a factorization,
so at a spectral zero this never means Lean's totalized 0/0 quotient.
No beta/modelEnergy/eta/critical mean or count occurs in the target. -/
def ActualSmallSpectrumRegularizationProposal (F : ActualFunnelFamily) : Prop :=
  ∀Z:Waist→ℂ→ℂ,ActualZetaContinuation Z →
    actualSmallSpectrumFinite F ∧
    ∃R:Waist→ℂ→ℂ,
      (∀s:Waist,AnalyticOnNhd ℂ (R s) (rightHalfPlane (1/2)) ∧
        ∀z∈rightHalfPlane (1/2),R s z≠0 ∧
          Z s z=sourceThreePhantomFactor s.val z*actualSmallSpectralPolynomial F s z*R s z) ∧
      ∀S:ℝ,0<S → ∀K:Set ℂ,IsCompact K → K⊆rightHalfPlane (1/2) →
        ∃c C:ℝ,0<c ∧ 0<C ∧ ∀s:Waist,s.val≤S → ∀z∈K,
          c≤‖R s z‖ ∧ ‖R s z‖≤C

end WP.V5.Spectral.SchulzeProposal
