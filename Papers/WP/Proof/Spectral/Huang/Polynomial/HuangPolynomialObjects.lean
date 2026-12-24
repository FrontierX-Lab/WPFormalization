import Mathlib.Tactic.Eqns
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real MeasureTheory Set Finset

/-- The paper's fixed classical multiplier input. These are ordinary smooth
test-function hypotheses, with no trace, volume, probability or spectral law. -/
structure HuangBump where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  compact_support : HasCompactSupport toFun
  even : Function.Even toFun
  nonneg : ∀ x, 0 ≤ toFun x
  integral_one : (∫ x, toFun x) = 1

def huangBumpConvolution (b : HuangBump) (x : ℝ) : ℝ :=
  ∫ t, b.toFun t * b.toFun (x - t)

/-- Index zero denotes the first convolution power. No Dirac function is
pretended to be an ordinary function at power zero. -/
def huangPositiveConvolutionPower (h : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  Nat.rec h (fun _ previous x => ∫ t, h t * previous (x - t))

theorem huangPositiveConvolutionPower_zero (h : ℝ → ℝ) :
    huangPositiveConvolutionPower h 0 = h := rfl

theorem huangPositiveConvolutionPower_succ (h : ℝ → ℝ) (j : ℕ) :
    huangPositiveConvolutionPower h (j+1) =
      fun x => ∫ t, h t * huangPositiveConvolutionPower h j (x-t) := rfl

attribute [eqns huangPositiveConvolutionPower_zero
  huangPositiveConvolutionPower_succ] huangPositiveConvolutionPower

-- Keep the original recursive-equation simplifier interface after explicit Nat.rec.
run_cmd Lean.Elab.Command.liftCoreM (Lean.Meta.markAsRecursive ``huangPositiveConvolutionPower)

def huangConvolutionTest (b : HuangBump) (j : ℕ) : ℝ → ℝ :=
  if j = 0 then fun _ => 0 else huangPositiveConvolutionPower (huangBumpConvolution b) (j - 1)

/-- This test is used for p(0)=0, precisely as in the paper. -/
def huangPolynomialTest (b : HuangBump) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ p.support, p.coeff j * huangConvolutionTest b j x

/-- The real value f(i/2), with the paper's Fourier convention e^(-iru). -/
def huangMultiplierA (b : HuangBump) : ℝ :=
  ∫ u, huangBumpConvolution b u * cosh (u / 2)

def HuangPolynomialBound (b : HuangBump) (p : Polynomial ℝ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x| ≤ Z

end WP.V5.Spectral
