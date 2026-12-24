import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditionalKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact expectations at the prefix of the original marked bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The two actual centered coordinates satisfy the exact block subtraction identity. -/
theorem actualMarkedBridgeScaledEndpoint_residual {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (z w : ℤ × ℤ) :
    actualMarkedBridgeScaledEndpoint k (z - w) =
      (Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt (k : ℝ)) •
          actualMarkedBridgeScaledEndpoint (m + k) z -
        (Real.sqrt (m : ℝ) / Real.sqrt (k : ℝ)) • actualMarkedBridgeScaledEndpoint m w := by
  have hm' : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  have hk' : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
  have hmk' : Real.sqrt ((m + k : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hm.trans_le (Nat.le_add_right m k))).ne'
  apply Prod.ext
  · change (Real.sqrt (k : ℝ))⁻¹ * (((z.1 - w.1 : ℤ)) : ℝ) =
      Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt (k : ℝ) *
          ((Real.sqrt ((m + k : ℕ) : ℝ))⁻¹ * (z.1 : ℝ)) -
        Real.sqrt (m : ℝ) / Real.sqrt (k : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * (w.1 : ℝ))
    rw [Int.cast_sub]
    field_simp [hm', hk', hmk']
  · change (Real.sqrt (k : ℝ))⁻¹ *
      ((((z.2 - w.2 : ℤ)) : ℝ) - (k : ℝ) * actualBCMarkedRedMean) =
      Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt (k : ℝ) *
          ((Real.sqrt ((m + k : ℕ) : ℝ))⁻¹ *
            ((z.2 : ℝ) - ((m + k : ℕ) : ℝ) * actualBCMarkedRedMean)) -
        Real.sqrt (m : ℝ) / Real.sqrt (k : ℝ) *
          ((Real.sqrt (m : ℝ))⁻¹ * ((w.2 : ℝ) - (m : ℝ) * actualBCMarkedRedMean))
    rw [Int.cast_sub]
    field_simp [hm', hk', hmk']
    push_cast
    ring

/-- Conditional prefix expectations under the true marked endpoint are given by its true
residual endpoint likelihood, integrated over the original prefix product law. -/
theorem actualMarkedBridgeConditioned_firstBlock_integral (m k : ℕ) (z : ℤ × ℤ)
    (hp : 0 < actualMarkedBridgePointMass (m + k) z) (F : (Fin m → ℕ × ℕ) → ℝ) :
    (∫ x, F (actualMarkedWordPartition m k x).1 ∂actualMarkedBridgeConditioned (m + k) z) =
      ∫ y, actualMarkedBridgePointMass k (z - actualMarkedWordSum y) /
        actualMarkedBridgePointMass (m + k) z * F y ∂actualMarkedWordProbability m := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let s (x : Fin (m + k) → ℕ × ℕ) := (actualMarkedWordPartition m k x).1
  let p := actualMarkedBridgeTerminalMass (m + k) z
  let w (y : Fin m → ℕ × ℕ) := p⁻¹ * actualMarkedBridgeTerminalMass k (z - actualMarkedWordSum y)
  have hs : Measurable s := measurable_fst.comp (actualMarkedWordPartition m k).measurable
  have hF : Measurable F := measurable_of_countable _
  have hP : p ≠ 0 := by
    intro he
    change 0 < p.toReal at hp
    simp [he] at hp
  have hw : ∀ᵐ y ∂actualMarkedWordProbability m, w y < ∞ := by
    filter_upwards with y
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hP) (measure_ne_top _ _)
  calc
    _ = ∫ y, F y ∂(actualMarkedBridgeConditioned (m + k) z).map s :=
      (integral_map hs.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(actualMarkedWordProbability m).withDensity w := by
      rw [actualMarkedBridgeConditioned_firstBlock_map]
    _ = ∫ y, (w y).toReal • F y ∂actualMarkedWordProbability m :=
      integral_withDensity_eq_integral_toReal_smul (measurable_of_countable w) hw F
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [w, p, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul]
      change (actualMarkedBridgePointMass (m + k) z)⁻¹ *
        actualMarkedBridgePointMass k (z - actualMarkedWordSum y) * F y = _
      ring

end WP.V5.Brownian.BC.OrdinaryOffspring
