import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.RemovableFactor
import Papers.WP.Proof.Spectral.ModelSpectrum.SourceFunnelSpectrumFamily

/-! Exact TYPE-only decomposition of the classical fixed-surface divisor
input. No inhabitant, sorry, arbitrary zeta field or eta/model equality is
introduced. The paper-specific pinching-family application remains OWN. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ModelZeta
open Complex Set
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next

/-- A genuine continuation must agree with the literal primitive Euler
product on its absolutely convergent half-plane. This condition prevents a
free holomorphic function from being substituted for the source Selberg zeta. -/
def ActualZetaContinuation (Z : Waist→ℂ→ℂ) : Prop :=
  ∀ s : Waist,DifferentiableOn ℂ (Z s) (rightHalfPlane (1/2)) ∧
    ∀z∈rightHalfPlane 1,Z s z=actualEulerProduct s z

/-- Exact classical existence target only; currently no inhabitant. -/
def ActualZetaContinuationExistsTarget : Prop := ∃ Z : Waist→ℂ→ℂ,ActualZetaContinuation Z

/-- Fixed actual infinite-area operator divisor. In Re z>1/2 the zeros are
L2 eigenvalues, and multiplicity1 implies a simple zero. These are classical
fixed-surface conclusions, with no uniform pinching, mean or eta conclusion. -/
def ActualRightDivisorTarget (F : ActualFunnelFamily) (Z : Waist→ℂ→ℂ) : Prop :=
  ∀ s : Waist,
    letI := F.discrete s
    letI := F.free s
    let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
    ∀z∈rightHalfPlane (1/2),
      (Z s z=0 ↔ ∃lam:ℝ,PartialSpectral.IsEigenvalue Op lam ∧ (lam:ℂ)=z*(1-z)) ∧
      (∀lam:ℝ,PartialSpectral.IsEigenvalue Op lam → (lam:ℂ)=z*(1-z) →
        PartialSpectral.multiplicity Op lam=1 → deriv (Z s) z≠0)

/-- The exact paper-owned uniform pinching goal for the CONSTRUCTED removable
function. Its existence is not an input field or an admitted classical leaf. -/
def ActualPinchingRegularizationTarget (Z : Waist→ℂ→ℂ) : Prop :=
  ∀S:ℝ,0<S → ∀K:Set ℂ,IsCompact K → K⊆rightHalfPlane (1/2) →
    ∃c C:ℝ,0<c ∧ c≤C ∧ ∀s:Waist,s.val≤S → ∀z∈K,
      c≤‖regularizedZeta (Z s) s.val z‖ ∧ ‖regularizedZeta (Z s) s.val z‖≤C

end WP.V5.Spectral.ModelZeta
