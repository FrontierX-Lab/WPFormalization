import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.HigherOrder.OriginPoissonParameterFamily

/-! The source CG11 family uses the actual canonical marked coefficients,
actual planar inverse and finite Poisson operators. Ordinary analytic phase
coordinates are separated from every G1 bound. The producer below assumes
none of the paper-new marked/amplitude/coefficient/remainder estimates. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- Ordinary normalized origin coordinates only. This proposition contains no
marked coefficient bound, asymptotic error, majorant or G1 assertion. -/
def OrdinaryOriginPhaseData (p : ℕ) (S Bc x Q : ℂ → ℂ)
    (Z : ℂ × ℂ → ℂ) (R rsrc : ℝ) : Prop :=
  0 < R ∧ 0 < rsrc ∧ rsrc < xCritical ∧
  AnalyticOnNhd ℂ S (Metric.ball 0 rsrc) ∧
  AnalyticOnNhd ℂ Bc (Metric.ball 0 rsrc) ∧
  AnalyticOnNhd ℂ x (Metric.ball 0 R) ∧
  AnalyticOnNhd ℂ Q (Metric.ball 0 R) ∧
  AnalyticOnNhd ℂ Z (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
  AnalyticOnNhd ℂ (fun v : ℂ × ℂ => phaseQuotient Z v.1 v.2)
    (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
  S 0 = 0 ∧ deriv S 0 = 2 ∧ Bc 0 = 1 ∧
  x 0 = 0 ∧ deriv x 0 = (2 : ℂ)⁻¹ ∧ Q 0 = 2 ∧
  (∀ t ∈ Ico (0 : ℝ) rsrc,
    S (t : ℂ) = (extractionS t : ℂ) ∧ Bc (t : ℂ) = (extractionB p t : ℂ)) ∧
  (∀ ν : ℂ, ‖ν‖ < R →
    x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) ∧ Q ν ≠ 0 ∧
    Z (0,ν) = 0 ∧ Z (ν,ν) = x ν) ∧
  (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R →
    phaseQuotient Z u ν ≠ 0 ∧ Z (u,ν) = u*phaseQuotient Z u ν ∧
    S (Z (u,ν))-u-ν*Complex.log (phaseQuotient Z u ν) =
      S (x ν)-ν+ν*Complex.log (Q ν))

/-- Common G1 extension of the unchanged actual finite marked coefficients.
It is a desired conclusion, separate from ordinary phase data. -/
def MarkedGevreyOneFamily (P : PsiTheory) (p : ℕ) (Ω : Set ℂ)
    (L : ℕ → ℂ → ℂ) (C B : ℝ) : Prop :=
  IsOpen Ω ∧ (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
  0 < C ∧ 0 < B ∧
  (∀ s, AnalyticOnNhd ℂ (L s) Ω) ∧
  (∀ z ∈ Ω, L 0 z = 1) ∧
  (∀ s Y, Y ∈ Icc (0 : ℝ) y₀ → L s Y = (markedCoefficient P p s Y : ℂ)) ∧
  (∀ s z, z ∈ Ω → ‖L s z‖ ≤ C*B^s*(s.factorial : ℝ))

/-- The actual leading saddle amplitude has its removable zero-density value
from the phase formula f0(nu,nu); no assignment to a singular square root is used. -/
def poissonLeadingAmplitude (P : PsiTheory) (p : ℕ) (Bc : ℂ → ℂ)
    (L : ℕ → ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (ν : ℂ) : ℂ :=
  originPoissonAmplitude P p 0 Bc L Z (ν,ν)

end WP.V5.Task2.HigherOrder.Remaining
