import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringFirstPassage
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerBridgeFourier

/-! Fourier inversion at the correct `-1` lattice point, on the exact
Budd–Curien ordinary offspring probabilities. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The Fourier coefficient of the original walk at `-1` is the exact
first-passage probability times the word length. -/
theorem actualBCOffspring_firstPassage_fourier {n : ℕ} [NeZero n] :
    let ν := Measure.pi (fun _ : Fin n => actualBCOffspringIncrement)
    (∫ t in -Real.pi..Real.pi,
      (integerBridgeCharacteristic actualBCOffspringIncrement t) ^ n * integerBridgePhase 1 t) =
    ((n : ℝ) * ν.real (firstPassageWord n)) • (2 * Real.pi : ℂ) := by
  intro ν
  let : IsProbabilityMeasure actualBCOffspringIncrement := actualBCOffspringIncrement_probability
  have hFactor : (n : ℝ≥0∞) * ν (firstPassageWord n) =
      ν {x | bridgeWordWalk x n = -1} := actualBCOffspring_firstPassageWord_probability_mul
  have hFactorReal : (n : ℝ) * ν.real (firstPassageWord n) =
      ν.real {x | ∑ i, x i = -1} := by
    simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      bridgeWordWalk_length] using congrArg ENNReal.toReal hFactor
  rw [hFactorReal]
  simpa only [neg_neg] using
    integerBridge_probability_fourier (n := n) actualBCOffspringIncrement (-1)

end WP.V5.Brownian.BC.OrdinaryOffspring
