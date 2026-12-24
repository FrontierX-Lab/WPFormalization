import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions
import Papers.WP.Proof.Volumes.OriginFiniteModel
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity

/-! One finite model, with actual formula and ordinary analytic branch data.
Every comparison bound is a producer conclusion, not a field of the branch
specification. All ranges use the same L and the same J=floor(kappa*h). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining2
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining

/-- Ordinary analytic continuations of the actual action/amplitude/inverse
parameter on a connected neighborhood of the physical interval. The real
traces and inverse equation fix the germs; no asymptotic estimate is included. -/
def OrdinaryMarkedSourceGerms (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ U ⊆ Metric.ball 0 xCritical ∧
  (∀ x ∈ Ico (0 : ℝ) xCritical, (x : ℂ) ∈ U) ∧
  AnalyticOnNhd ℂ S U ∧ AnalyticOnNhd ℂ Bc U ∧ AnalyticOnNhd ℂ Yc U ∧
  S 0 = 0 ∧ deriv S 0 = 2 ∧ Bc 0 = 1 ∧ Yc 0 = 0 ∧
  (∀ z ∈ U, Yc z ∈ Ω ∧ X (Yc z) = z ∧ Bc z ≠ 0) ∧
  (∀ x ∈ Ico (0 : ℝ) xCritical,
    S (x : ℂ) = (extractionS x : ℂ) ∧ Bc (x : ℂ) = (extractionB p x : ℂ) ∧
    Yc (x : ℂ) = (inverseY x : ℂ))

/-- The actual unnormalized finite marked model J_h P_J of the source. -/
def sourceFiniteModel (g p : ℕ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ : ℝ) (z : ℂ) : ℂ :=
  let h : ℝ := complexity g p
  (markedModel g p 0/Real.pi : ℂ)*Complex.exp ((h : ℂ)*S z)*Bc z*
    finiteMarkedFactor L h ⌊κ*h⌋₊ (Yc z)

/-- The original generating function is an existing derivative of Phi. -/
def sourceMarkedFunction (P : PsiTheory) (g p : ℕ) : ℂ → ℂ := iteratedDeriv p (Phi P g)

def sourceCentered (F : ℂ → ℂ) (x σ : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-(k : ℂ)*w/(σ : ℂ))*F ((x : ℂ)*Complex.exp (w/(σ : ℂ)))/F x

def sourceModelRelativeError (P : PsiTheory) (g p : ℕ) (L : ℕ → ℂ → ℂ)
    (S Bc Yc : ℂ → ℂ) (κ : ℝ) (x : ℝ) : ℂ :=
  sourceMarkedFunction P g p x/sourceFiniteModel g p L S Bc Yc κ x-1

end WP.V5.Task2.HigherOrder.Remaining2
