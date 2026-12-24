import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianPrefixKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgePrefixReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCBridgeWeightedWeakConvergence

/-! Weak limits of macroscopic prefixes of the original endpoint-conditioned marked word. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)

/-- The exact Gaussian likelihood parameters from the block lengths and original endpoint. -/
def actualMarkedBridgePrefixParameters (m k : ℕ) (z : ℤ × ℤ) :
    MarkedBridgePrefixParameters :=
  (((m + k : ℕ) : ℝ) / (k : ℝ),
    Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt (k : ℝ),
    Real.sqrt (m : ℝ) / Real.sqrt (k : ℝ), actualMarkedBridgeScaledEndpoint (m + k) z)

private theorem actualPrefixTest_exact {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (z : ℤ × ℤ) (f : Endpoint →ᵇ ℝ) (y : Fin m → ℕ × ℕ) :
    actualMarkedBridgeGaussianPrefixTest (actualMarkedBridgePrefixParameters m k z) f
      (actualMarkedBridgeEuclideanEndpoint y) =
        ((m + k : ℕ) : ℝ) / (k : ℝ) *
          (actualMarkedBridgeGaussianDensity
            (actualMarkedBridgeScaledEndpoint k (z - actualMarkedWordSum y)) /
            actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint (m + k) z)) *
          f (actualMarkedBridgeEuclideanEndpoint y) := by
  change (actualMarkedBridgeGaussianPrefixWeight (actualMarkedBridgePrefixParameters m k z)
    (actualMarkedBridgeEuclideanEndpoint y)) * _ = _
  unfold actualMarkedBridgeGaussianPrefixWeight actualMarkedBridgePrefixParameters
  change ((m + k : ℕ) : ℝ) / (k : ℝ) *
    (actualMarkedBridgeGaussianDensity
      ((Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt (k : ℝ)) •
          actualMarkedBridgeScaledEndpoint (m + k) z -
        (Real.sqrt (m : ℝ) / Real.sqrt (k : ℝ)) •
          actualMarkedBridgeScaledEndpoint m (actualMarkedWordSum y)) /
      actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint (m + k) z)) * _ = _
  rw [← actualMarkedBridgeScaledEndpoint_residual hm hk]

private theorem actualPrefixTest_integral_error {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (z : ℤ × ℤ) (hp : 0 < actualMarkedBridgePointMass (m + k) z)
    (f : Endpoint →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε)
    (hApprox : ∀ w : ℤ × ℤ,
      |actualMarkedBridgePointMass k (z - w) / actualMarkedBridgePointMass (m + k) z -
          ((m + k : ℕ) : ℝ) / (k : ℝ) *
            (actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint k (z - w)) /
              actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint (m + k) z))|
          < ε / (‖f‖ + 1)) :
    |(∫ x, f (actualMarkedBridgeEuclideanEndpoint (actualMarkedWordPartition m k x).1)
        ∂actualMarkedBridgeConditioned (m + k) z) -
      (∫ x, actualMarkedBridgeGaussianPrefixTest (actualMarkedBridgePrefixParameters m k z) f x
        ∂(actualMarkedBridgeEndpointLaw m : Measure Endpoint))| < ε := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let μ := actualMarkedWordProbability m
  let A (y : Fin m → ℕ × ℕ) := actualMarkedBridgePointMass k (z - actualMarkedWordSum y) /
    actualMarkedBridgePointMass (m + k) z * f (actualMarkedBridgeEuclideanEndpoint y)
  let g := actualMarkedBridgeGaussianPrefixTest (actualMarkedBridgePrefixParameters m k z) f
  let B (y : Fin m → ℕ × ℕ) := g (actualMarkedBridgeEuclideanEndpoint y)
  have hDen : 0 < ‖f‖ + 1 := by positivity
  have hDiff (y : Fin m → ℕ × ℕ) : ‖A y - B y‖ ≤ ε / (‖f‖ + 1) * ‖f‖ := by
    unfold A B g
    rw [actualPrefixTest_exact hm hk, ← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hApprox (actualMarkedWordSum y)).le (f.norm_coe_le_norm _)
      (norm_nonneg _) (div_nonneg hε.le hDen.le)
  have hBi : Integrable B μ := Integrable.of_bound
    (measurable_of_countable B).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun y => g.norm_coe_le_norm (actualMarkedBridgeEuclideanEndpoint y))
  have hAi : Integrable A μ := by
    have h := Integrable.of_bound
      (measurable_of_countable (fun y => A y - B y)).aestronglyMeasurable
      (ε / (‖f‖ + 1) * ‖f‖) (μ := μ) (Eventually.of_forall hDiff)
    have hEq : (fun y => A y - B y) + B = A := funext fun y => sub_add_cancel (A y) (B y)
    rw [← hEq]
    exact h.add hBi
  rw [actualMarkedBridgeConditioned_firstBlock_integral m k z hp
    (fun y => f (actualMarkedBridgeEuclideanEndpoint y))]
  change |(∫ y, A y ∂μ) - (∫ x, g x ∂μ.map actualMarkedBridgeEuclideanEndpoint)| < ε
  rw [integral_map (measurable_of_countable _).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]
  change |(∫ y, A y ∂μ) - (∫ y, B y ∂μ)| < ε
  rw [← integral_sub hAi hBi, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (Eventually.of_forall hDiff))
  rw [probReal_univ, mul_one, mul_comm, ← mul_div_assoc, div_lt_iff₀ hDen]
  nlinarith

/-- For macroscopic splits of an original marked word, conditioning on the actual joint lattice
endpoint gives the Gaussian-weighted weak limit of its centered two-coordinate prefix endpoint. -/
theorem actualMarkedBridgeConditioned_prefix_weak_limit
    (m k : ℕ → ℕ) (z : ℕ → ℤ × ℤ) (a₀ : MarkedBridgePrefixParameters)
    (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hFrac : ∀ᶠ i in atTop, δ * ((m i + k i : ℕ) : ℝ) ≤ (k i : ℝ))
    (hPar : Tendsto (fun i => actualMarkedBridgePrefixParameters (m i) (k i) (z i))
      atTop (𝓝 a₀)) (f : Endpoint →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f (actualMarkedBridgeEuclideanEndpoint
        (actualMarkedWordPartition (m i) (k i) x).1)
      ∂actualMarkedBridgeConditioned (m i + k i) (z i)) atTop
        (𝓝 (∫ x, actualMarkedBridgeGaussianPrefixTest a₀ f x
          ∂(actualMarkedBridgeGaussianLaw : Measure Endpoint))) := by
  let a i := actualMarkedBridgePrefixParameters (m i) (k i) (z i)
  let A (i : ℕ) : ℝ := ∫ x, f (actualMarkedBridgeEuclideanEndpoint
    (actualMarkedWordPartition (m i) (k i) x).1) ∂actualMarkedBridgeConditioned (m i + k i) (z i)
  let B (i : ℕ) : ℝ := ∫ x, actualMarkedBridgeGaussianPrefixTest (a i) f x
    ∂(actualMarkedBridgeEndpointLaw (m i) : Measure Endpoint)
  have hB := actualMarkedBridgeGaussianPrefixTest_eventually_bounded hPar f
  obtain ⟨C, hC, hBound⟩ := hB
  have hLim := integral_varying_bounded_continuous_tendsto
    (actualMarkedBridgeEndpointLaw_tendsto.comp hm)
    (actualMarkedBridgeGaussianPrefixTest a₀ f)
    (fun i => actualMarkedBridgeGaussianPrefixTest (a i) f)
    (fun i => (actualMarkedBridgeGaussianPrefixTest (a i) f).continuous.measurable)
    C hC hBound (fun K hK => actualMarkedBridgeGaussianPrefixTest_tendstoUniformlyOn hPar f K hK)
  let d (i : ℕ) := actualMarkedBridgeScaledEndpoint (m i + k i) (z i)
  have hd : Tendsto d atTop (𝓝 a₀.2.2.2) :=
    (continuous_snd.snd.snd.continuousAt.tendsto.comp hPar)
  let K := insert a₀.2.2.2 (range d)
  have hK : IsCompact K := hd.isCompact_insert_range
  have hKne : K.Nonempty := insert_nonempty _ _
  obtain ⟨c, hc, hCbound⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  have hPos := (show Tendsto (fun i => m i + k i) atTop atTop from
    tendsto_atTop_mono (fun i => Nat.le_add_left (k i) (m i)) hk).eventually hCbound
  have hDiff : Tendsto (fun i => A i - B i) atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := actualMarkedBridge_likelihoodRatio_uniform_limit hK hKne δ
      (ε / (‖f‖ + 1)) hδ (div_pos hε (by positivity))
    filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ)),
      hk.eventually (eventually_gt_atTop (0 : ℕ)), hk.eventually (eventually_ge_atTop N),
      hFrac, hPos] with i hmi hki hNi hFi hPi
    have hz : d i ∈ K := mem_insert_of_mem _ (mem_range_self _)
    have hp : 0 < actualMarkedBridgePointMass (m i + k i) (z i) :=
      pos_of_mul_pos_right (hc.trans_le (hPi (z i) hz)) (Nat.cast_nonneg _)
    change dist (A i - B i) 0 < ε
    rw [Real.dist_eq, sub_zero]
    exact actualPrefixTest_integral_error hmi hki (z i) hp f hε
      (fun w => hN (m i) (k i) hNi hFi (z i) w hz)
  have hSum := hDiff.add hLim
  rw [zero_add] at hSum
  exact hSum.congr' (Eventually.of_forall fun i => sub_add_cancel (A i) (B i))

end WP.V5.Brownian.BC.OrdinaryOffspring
