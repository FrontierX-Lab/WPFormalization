import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditioning

/-! The exact conditional weighting kernels of the two original word blocks. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The literal remaining endpoint weight on any original block. -/
def actualMarkedBridgeTerminalMass (n : ℕ) (z : ℤ × ℤ) : ℝ≥0∞ :=
  actualMarkedWordProbability n {x | actualMarkedWordSum x = z}

/-- Under exact endpoint conditioning, the original prefix law has the
original product-law density furnished by the terminal block. -/
theorem actualMarkedBridgeConditioned_firstBlock_map (m k : ℕ) (z : ℤ × ℤ) :
    (actualMarkedBridgeConditioned (m + k) z).map
        (fun x => (actualMarkedWordPartition m k x).1) =
      (actualMarkedWordProbability m).withDensity (fun y =>
        (actualMarkedBridgeTerminalMass (m + k) z)⁻¹ *
          actualMarkedBridgeTerminalMass k (z - actualMarkedWordSum y)) := by
  let s (x : Fin (m + k) → ℕ × ℕ) := (actualMarkedWordPartition m k x).1
  let μ := actualMarkedWordProbability (m + k)
  let E : Set (Fin (m + k) → ℕ × ℕ) := {x | actualMarkedWordSum x = z}
  let a := (μ E)⁻¹
  let f (y : Fin m → ℕ × ℕ) := actualMarkedBridgeTerminalMass k (z - actualMarkedWordSum y)
  have hf : Measurable f := measurable_of_countable _
  have hs : Measurable s := measurable_fst.comp (actualMarkedWordPartition m k).measurable
  ext B hB
  change ((a • μ.restrict E).map s) B =
    ((actualMarkedWordProbability m).withDensity (fun y => a * f y)) B
  rw [Measure.map_apply hs hB, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs hB), withDensity_apply _ hB,
    lintegral_const_mul a hf]
  congr 1
  exact actualMarkedBridge_firstBlock m k B z

/-- Under exact endpoint conditioning, the original suffix law has the
original product-law density furnished by the initial block. -/
theorem actualMarkedBridgeConditioned_lastBlock_map (m k : ℕ) (z : ℤ × ℤ) :
    (actualMarkedBridgeConditioned (m + k) z).map
        (fun x => (actualMarkedWordPartition m k x).2) =
      (actualMarkedWordProbability k).withDensity (fun y =>
        (actualMarkedBridgeTerminalMass (m + k) z)⁻¹ *
          actualMarkedBridgeTerminalMass m (z - actualMarkedWordSum y)) := by
  let s (x : Fin (m + k) → ℕ × ℕ) := (actualMarkedWordPartition m k x).2
  let μ := actualMarkedWordProbability (m + k)
  let E : Set (Fin (m + k) → ℕ × ℕ) := {x | actualMarkedWordSum x = z}
  let a := (μ E)⁻¹
  let f (y : Fin k → ℕ × ℕ) := actualMarkedBridgeTerminalMass m (z - actualMarkedWordSum y)
  have hf : Measurable f := measurable_of_countable _
  have hs : Measurable s := measurable_snd.comp (actualMarkedWordPartition m k).measurable
  ext B hB
  change ((a • μ.restrict E).map s) B =
    ((actualMarkedWordProbability k).withDensity (fun y => a * f y)) B
  rw [Measure.map_apply hs hB, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs hB), withDensity_apply _ hB,
    lintegral_const_mul a hf]
  congr 1
  exact actualMarkedBridge_lastBlock m k B z

end WP.V5.Brownian.BC.OrdinaryOffspring
