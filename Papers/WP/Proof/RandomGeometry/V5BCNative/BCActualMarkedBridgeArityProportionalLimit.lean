import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityFiniteDimensional
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeProportionalParameters

/-! The continuous original arity bridge at proportional traversal times. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

local instance proportionalArityMeasurable : MeasurableSpace ArityPath := borel ArityPath
local instance proportionalArityBorel : BorelSpace ArityPath := ⟨rfl⟩

/-- At the starts of arbitrary positive proportional pieces, the original conditioned traversal
has the exact Gaussian-weighted cumulative finite-dimensional limit. -/
theorem actualMarkedBridgeArityPath_proportional_finite_dimensional_limit {r : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (ha : ∀ j, 0 < a j) (hA : ∑ j, a j < 1)
    (z : ℕ → ℤ × ℤ) {d₀ : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d₀))
    (f : EuclideanSpace ℝ (Fin r) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f (actualMarkedBridgeArityEvaluation
      (actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le) x)
      ∂actualMarkedBridgeArityPathLaw n (z n)) atTop
        (𝓝 (∫ x, f (actualMarkedBridgeArityBlockValues (fun j => Real.sqrt (a j)) x)
          ∂actualMarkedBridgeGaussianMultiblockMeasure
            (actualMarkedBridgeProportionalParameters a d₀))) := by
  let b (n : ℕ) (j : Fin r) := actualMarkedBridgeProportionalLength n (a j)
  let k (n : ℕ) := actualMarkedBridgeProportionalTerminal n a
  let δ := 1 - ∑ j, a j
  let p₀ := actualMarkedBridgeProportionalParameters a d₀
  let s₀ := actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le
  have hδ : 0 < δ := sub_pos.mpr hA
  have hSum (n : ℕ) : (∑ j, b n j) + k n = n :=
    actualMarkedBridgeProportionalLength_sum_add_terminal a (fun j => (ha j).le) hA.le n
  have hB (j : Fin r) : Tendsto (fun n => b n j) atTop atTop :=
    actualMarkedBridgeProportionalLength_tendsto_atTop (ha j)
  have hK : Tendsto k atTop atTop :=
    actualMarkedBridgeProportionalTerminal_tendsto_atTop a (fun j => (ha j).le) hA
  have hPar := actualMarkedBridgeProportionalParameters_tendsto a (fun j => (ha j).le) hA z hz
  have hH := actualMarkedBridgeProportionalHeightScale_tendsto a (fun j => (ha j).le) hA.le
  have hT := actualMarkedBridgeProportionalTime_tendsto a (fun j => (ha j).le) hA.le
  have hMass : ∀ᶠ n in atTop, 0 < actualMarkedBridgePointMass n (z n) := by
    let E := insert d₀ (range fun n => actualMarkedBridgeScaledEndpoint n (z n))
    obtain ⟨c, hc, hC⟩ := actualMarkedBridge_pointMass_uniform_lower_on
      (K := E) hz.isCompact_insert_range (insert_nonempty _ _)
    filter_upwards [hC] with n hn
    exact pos_of_mul_pos_right
      (hc.trans_le (hn (z n) (mem_insert_of_mem _ (mem_range_self n)))) (Nat.cast_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hMass
  let q (i : ℕ) := i + N
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have hPos : ∀ i, 0 < actualMarkedBridgePointMass ((∑ j, b (q i) j) + k (q i)) (z (q i)) := by
    intro i
    rw [hSum]
    exact hN (q i) (Nat.le_add_left N i)
  have hFrac : ∀ᶠ i in atTop, δ * (((∑ j, b (q i) j) + k (q i) : ℕ) : ℝ) ≤ (k (q i) : ℝ) := by
    filter_upwards with i
    rw [hSum]
    exact actualMarkedBridgeProportionalTerminal_lower a (fun j => (ha j).le) hA.le (q i)
  have hp₀ : 0 ≤ p₀.1 := one_div_nonneg.mpr hδ.le
  have h := actualMarkedBridgeArityPath_finite_dimensional_limit hr
    (fun i => b (q i)) (fun i => k (q i)) (fun i => z (q i)) p₀ hp₀ hPos
    (fun j => (hB j).comp hq) (hK.comp hq) δ hδ hFrac (hPar.comp hq)
    (fun j => Real.sqrt (a j)) (hH.comp hq) s₀ (hT.comp hq) f
  apply (tendsto_add_atTop_iff_nat N).mp
  apply h.congr'
  filter_upwards with i
  rw [hSum]

end WP.V5.Brownian.BC.OrdinaryOffspring
