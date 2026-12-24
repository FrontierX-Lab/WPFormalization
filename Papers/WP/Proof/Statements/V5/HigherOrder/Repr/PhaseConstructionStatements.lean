import Papers.WP.Proof.Analysis.V5SourcePhaseConstructionComplete
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.PhaseChangeDefinitions

/-! The actual divided-difference integral and the convergent eta equation in
the source phase construction. No local comparison or G1 estimate is an input. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.V5.Task2.HigherOrder.Repr
open WP

/-- The analytic saddle constant, using the single logarithm of the nonzero Q. -/
def sourcePhaseConstant (S x Q : ℂ → ℂ) (ν : ℂ) : ℂ :=
  S (x ν)-ν+ν*Complex.log (Q ν)

/-- The residual with its double zero at the saddle. -/
def sourcePhaseResidual (S x Q : ℂ → ℂ) (z ν : ℂ) : ℂ :=
  S z-Q ν*z+ν*Complex.log (Q ν)-sourcePhaseConstant S x Q ν

/-- The regular quotient phi/(z-x)^2 is defined by its exact finite-segment integral,
so its value at the saddle is retained instead of assigning zero to 0/0. -/
def sourcePhaseSecondIntegral (S x : ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1,
    ((1-t:ℝ):ℂ)*iteratedDeriv 2 S (x v.2+(t:ℂ)*(v.1-x v.2))

/-- The source series starts at m=2; exponents m-2 are valid in every retained term. -/
def sourceEtaTail (x Q : ℂ → ℂ) (v : ℂ × ℂ) (η : ℂ) (m : ℕ) : ℂ :=
  if 2 ≤ m then (-1:ℂ)^(m-1)/(m:ℂ)*(Q v.2)⁻¹^m*(v.1-x v.2)^(m-2)*η^m else 0

def sourceEtaEquation (S x Q : ℂ → ℂ) (v : ℂ × ℂ) (η : ℂ) : ℂ :=
  sourcePhaseSecondIntegral S x v-η+v.2*∑' m : ℕ, sourceEtaTail x Q v η m

/-- The actual forward coordinate u=z*(c+(z-x)*eta). -/
def sourceForwardPhase (x Q : ℂ → ℂ) (η : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  v.1*(Q v.2+(v.1-x v.2)*η v)

/-- All integral, implicit-equation and inverse-coordinate clauses use the same
saddle x, the same eta and the same inverse Z on a fixed polydisk. -/
theorem phase_construction_integral_eta (S : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hS0 : S 0 = 0) (hsreal : (deriv S 0).im = 0) (hspos : 0 < (deriv S 0).re) :
    ∃ R : ℝ, 0 < R ∧ ∃ x Q : ℂ → ℂ, ∃ η Z : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ x (Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ Q (Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ η (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ Z (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ (sourcePhaseSecondIntegral S x) (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      x 0 = 0 ∧ deriv x 0 = (deriv S 0)⁻¹ ∧ Q 0 = deriv S 0 ∧
      η 0 = iteratedDeriv 2 S 0/2 ∧
      (∀ ν : ℂ, ‖ν‖ < R →
        x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) ∧ Q ν ≠ 0 ∧
        (ν ≠ 0 → Q ν = ν/x ν) ∧
        sourcePhaseResidual S x Q (x ν) ν = 0 ∧
        deriv (fun z => sourcePhaseResidual S x Q z ν) (x ν) = 0 ∧
        sourceForwardPhase x Q η (x ν,ν) = ν) ∧
      (∀ z ν : ℂ, ‖z‖ < R → ‖ν‖ < R →
        sourcePhaseResidual S x Q z ν =
          (z-x ν)^2*sourcePhaseSecondIntegral S x (z,ν) ∧
        Summable (sourceEtaTail x Q (z,ν) (η (z,ν))) ∧
        sourceEtaEquation S x Q (z,ν) (η (z,ν)) = 0) ∧
      AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => sourceEtaEquation S x Q v.1 v.2)
        ((0,0),iteratedDeriv 2 S 0/2) ∧
      sourceEtaEquation S x Q (0,0) (iteratedDeriv 2 S 0/2) = 0 ∧
      deriv (fun e : ℂ => sourceEtaEquation S x Q (0,0) e) (iteratedDeriv 2 S 0/2) = -1 ∧
      deriv (fun z : ℂ => sourceForwardPhase x Q η (z,0)) 0 = deriv S 0 ∧
      (∀ z : ℂ, ‖z‖ < R → sourceForwardPhase x Q η (z,0) = S z) ∧
      (∀ ν : ℂ, ‖ν‖ < R → Z (0,ν) = 0 ∧ Z (ν,ν) = x ν) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R →
        sourceForwardPhase x Q η (Z (u,ν),ν) = u ∧
        phaseQuotient Z u ν ≠ 0 ∧
        S (Z (u,ν))-u-ν*Complex.log (phaseQuotient Z u ν) = sourcePhaseConstant S x Q ν) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        Z (sourceForwardPhase x Q η v,v.2) = v.1) := by
  exact WP.Analysis.V5.phase_construction_integral_eta_proved S hS hS0 hsreal hspos

end WP.V5.Task2.HigherOrder.Repr
