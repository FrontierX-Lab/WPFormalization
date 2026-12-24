import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Analysis.RealBessel
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! Literal analytic definitions from the v5 Brownian appendix. They refer to the
project's actual Bessel series and actual first J0 zero. These definitions do not
construct the BC Markov chain, a WP surface, or a Brownian metric-measure law. -/
noncomputable section
namespace WP.V5.Brownian
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal

/-- The BC Brownian-sphere distance convention, exactly as in (21.2). -/
def cWP : ℝ := 2 * Real.pi / Real.sqrt (3 * WP.firstJ₀Zero)

/-- Full-area constant, not an independently chosen normalization. -/
def vWP : ℝ := 2 * Real.pi / cWP ^ 4

/-- The actual real-axis J0 series. -/
def J0 (t : ℝ) : ℝ := (WP.besselJ₀ (t : ℂ)).re

/-- The actual real-axis J1 series. -/
def J1 (t : ℝ) : ℝ := (WP.besselJ₁ (t : ℂ)).re

def H (θ : ℝ) : ℝ := J0 (WP.firstJ₀Zero * θ / Real.pi)

/-- The removable value at θ=0 is specified explicitly, not filled by an axiom. -/
def Fcrit (θ : ℝ) : ℝ :=
  if θ = 0 then (WP.firstJ₀Zero / (2 * Real.pi)) ^ 2
  else WP.firstJ₀Zero / (2 * Real.pi * θ) *
    J1 (WP.firstJ₀Zero * θ / Real.pi)

def xiCrit : ℝ := WP.firstJ₀Zero / (2 * Real.pi ^ 2) * J1 WP.firstJ₀Zero

def coefficientConstant : ℝ := WP.firstJ₀Zero /
  (2 * Real.sqrt 2 * Real.pi ^ (5 / 2 : ℝ))

abbrev SpineType := {θ : ℝ // θ ∈ Ico 0 Real.pi}

def orientedSplitDensity (θ a b : ℝ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b ∧ θ < a + b ∧ a + b < Real.pi
  then Fcrit a * H b / H θ else 0

def spineTransitionDensity (θ b : ℝ) : ℝ :=
  2 * H b / H θ * ∫ a in Icc (max 0 (θ - b)) (Real.pi - b), Fcrit a

def stationaryTypeDensity (b : ℝ) : ℝ :=
  H b * deriv H (Real.pi - b) / Real.cos WP.firstJ₀Zero

/-- These are literal Borel densities. Probability and invariance are theorems,
not fields asserted while defining the actual measures. -/
def spineTransitionMeasure (θ : SpineType) : Measure ℝ :=
  (volume.restrict (Ico 0 Real.pi)).withDensity
    (fun b => ENNReal.ofReal (spineTransitionDensity θ b))

def stationaryTypeMeasure : Measure ℝ :=
  (volume.restrict (Ico 0 Real.pi)).withDensity
    (fun b => ENNReal.ofReal (stationaryTypeDensity b))

/-- Positive actual split-angle pairs; this type specifies no probability law. -/
abbrev LabelStep := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}

def labelIncrement (p : LabelStep) : ℝ :=
  2 * Real.log (Real.sin p.val.1 / Real.sin (p.val.1 + p.val.2))

def spineLabel (steps : ℕ → LabelStep) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, labelIncrement (steps i)

/-- Numeric part of (Y.15); the original ambient GP comparison is a separate
blocked geometric obligation and is not replaced by this numerical estimate. -/
def intermediateSize (R α L : ℝ) : ℕ := Nat.ceil ((R * L / α) ^ 4)

def badTransportMass (R α ε L : ℝ) : ℝ :=
  ((intermediateSize R α L : ℝ) + 1) * Real.exp (-ε * L) / (vWP * L ^ 4)

end WP.V5.Brownian
