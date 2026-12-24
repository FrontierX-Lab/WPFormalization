import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockGaussian
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgePrefixReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCBridgeWeightedWeakConvergence

/-! Finite-dimensional Gaussian limits of original marked bridge block displacements. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem conditional_multiblock_integral_error {r k : ℕ} (l : Fin r → ℕ)
    (hl : ∀ j, 0 < l j) (hk : 0 < k) (z : ℤ × ℤ)
    (hp : 0 < actualMarkedBridgePointMass ((∑ j, l j) + k) z) (f : BlockEndpoints r →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hApprox : ∀ w : ℤ × ℤ,
      |actualMarkedBridgePointMass k (z - w) / actualMarkedBridgePointMass ((∑ j, l j) + k) z -
          (((∑ j, l j) + k : ℕ) : ℝ) / (k : ℝ) *
            (actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint k (z - w)) /
              actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint
                ((∑ j, l j) + k) z))| < ε / (‖f‖ + 1)) :
    |(∫ x, f (actualMarkedWordMultiblockEndpoints l
        (actualMarkedWordPartition (∑ j, l j) k x).1)
        ∂actualMarkedBridgeConditioned ((∑ j, l j) + k) z) -
      (∫ x, actualMarkedBridgeGaussianMultiblockTest (actualMarkedBridgeMultiblockParameters l k z)
        f x ∂(actualMarkedBridgeMultiblockEndpointLaw l : Measure (BlockEndpoints r)))| < ε := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let m := ∑ j, l j
  let μ := actualMarkedWordProbability m
  let d := actualMarkedWordMultiblockEndpoints l
  let A (y : Fin m → ℕ × ℕ) := actualMarkedBridgePointMass k (z - actualMarkedWordSum y) /
    actualMarkedBridgePointMass (m + k) z * f (d y)
  let g := actualMarkedBridgeGaussianMultiblockTest (actualMarkedBridgeMultiblockParameters l k z) f
  let B (y : Fin m → ℕ × ℕ) := g (d y)
  have hDen : 0 < ‖f‖ + 1 := by positivity
  have hDiff (y : Fin m → ℕ × ℕ) : ‖A y - B y‖ ≤ ε / (‖f‖ + 1) * ‖f‖ := by
    unfold A B g d
    rw [actualMarkedBridgeGaussianMultiblockTest_apply_actual l hl hk, ← sub_mul, norm_mul,
      Real.norm_eq_abs]
    exact mul_le_mul (hApprox (actualMarkedWordSum y)).le (f.norm_coe_le_norm _)
      (norm_nonneg _) (div_nonneg hε.le hDen.le)
  have hBi : Integrable B μ := Integrable.of_bound
    (measurable_of_countable B).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun y => g.norm_coe_le_norm (d y))
  have hAi : Integrable A μ := by
    have h := Integrable.of_bound
      (measurable_of_countable (fun y => A y - B y)).aestronglyMeasurable
      (ε / (‖f‖ + 1) * ‖f‖) (μ := μ) (Eventually.of_forall hDiff)
    have hEq : (fun y => A y - B y) + B = A := funext fun y => sub_add_cancel (A y) (B y)
    rw [← hEq]
    exact h.add hBi
  rw [actualMarkedBridgeConditioned_firstBlock_integral m k z hp (fun y => f (d y))]
  change |(∫ y, A y ∂μ) - (∫ x, g x ∂μ.map d)| < ε
  rw [integral_map (measurable_of_countable d).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]
  change |(∫ y, A y ∂μ) - (∫ y, B y ∂μ)| < ε
  rw [← integral_sub hAi hBi, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (Eventually.of_forall hDiff))
  rw [probReal_univ, mul_one, mul_comm, ← mul_div_assoc, div_lt_iff₀ hDen]
  nlinarith

/-- Under the original joint endpoint conditioning, any fixed finite family of growing
consecutive blocks converges jointly to its original Gaussian laws with the terminal weight. -/
theorem actualMarkedBridgeConditioned_multiblock_weak_limit {r : ℕ}
    (l : ℕ → Fin r → ℕ) (k : ℕ → ℕ) (z : ℕ → ℤ × ℤ)
    (p₀ : MarkedBridgeMultiblockParameters r)
    (hl : ∀ j, Tendsto (fun i => l i j) atTop atTop) (hk : Tendsto k atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hFrac : ∀ᶠ i in atTop, δ * (((∑ j, l i j) + k i : ℕ) : ℝ) ≤ (k i : ℝ))
    (hPar : Tendsto (fun i => actualMarkedBridgeMultiblockParameters (l i) (k i) (z i))
      atTop (𝓝 p₀)) (f : BlockEndpoints r →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f (actualMarkedWordMultiblockEndpoints (l i)
        (actualMarkedWordPartition (∑ j, l i j) (k i) x).1)
      ∂actualMarkedBridgeConditioned ((∑ j, l i j) + k i) (z i)) atTop
        (𝓝 (∫ x, actualMarkedBridgeGaussianMultiblockTest p₀ f x
          ∂(actualMarkedBridgeMultiblockGaussianLaw r : Measure (BlockEndpoints r)))) := by
  let p i := actualMarkedBridgeMultiblockParameters (l i) (k i) (z i)
  let n (i : ℕ) := (∑ j, l i j) + k i
  let A (i : ℕ) : ℝ := ∫ x, f (actualMarkedWordMultiblockEndpoints (l i)
    (actualMarkedWordPartition (∑ j, l i j) (k i) x).1) ∂actualMarkedBridgeConditioned (n i) (z i)
  let B (i : ℕ) : ℝ := ∫ x, actualMarkedBridgeGaussianMultiblockTest (p i) f x
    ∂(actualMarkedBridgeMultiblockEndpointLaw (l i) : Measure (BlockEndpoints r))
  obtain ⟨C, hC, hBound⟩ := actualMarkedBridgeGaussianMultiblockTest_eventually_bounded hPar f
  have hLim := integral_varying_bounded_continuous_tendsto
    (actualMarkedBridgeMultiblockEndpointLaw_tendsto l hl)
    (actualMarkedBridgeGaussianMultiblockTest p₀ f)
    (fun i => actualMarkedBridgeGaussianMultiblockTest (p i) f)
    (fun i => (actualMarkedBridgeGaussianMultiblockTest (p i) f).continuous.measurable)
    C hC hBound (fun K hK =>
      actualMarkedBridgeGaussianMultiblockTest_tendstoUniformlyOn hPar f K hK)
  let d (i : ℕ) := actualMarkedBridgeScaledEndpoint (n i) (z i)
  have hd : Tendsto d atTop (𝓝 p₀.2.2.2) := continuous_snd.snd.snd.continuousAt.tendsto.comp hPar
  let K := insert p₀.2.2.2 (range d)
  have hK : IsCompact K := hd.isCompact_insert_range
  have hKne : K.Nonempty := insert_nonempty _ _
  obtain ⟨c, hc, hCbound⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  have hPos := (show Tendsto n atTop atTop from
    tendsto_atTop_mono (fun i => Nat.le_add_left (k i) (∑ j, l i j)) hk).eventually hCbound
  have hLpos : ∀ᶠ i in atTop, ∀ j, 0 < l i j :=
    eventually_all.mpr (fun j => (hl j).eventually (eventually_gt_atTop (0 : ℕ)))
  have hDiff : Tendsto (fun i => A i - B i) atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := actualMarkedBridge_likelihoodRatio_uniform_limit hK hKne δ
      (ε / (‖f‖ + 1)) hδ (div_pos hε (by positivity))
    filter_upwards [hLpos, hk.eventually (eventually_gt_atTop (0 : ℕ)),
      hk.eventually (eventually_ge_atTop N), hFrac, hPos] with i hli hki hNi hFi hPi
    have hz : d i ∈ K := mem_insert_of_mem _ (mem_range_self _)
    have hp : 0 < actualMarkedBridgePointMass (n i) (z i) :=
      pos_of_mul_pos_right (hc.trans_le (hPi (z i) hz)) (Nat.cast_nonneg _)
    change dist (A i - B i) 0 < ε
    rw [Real.dist_eq, sub_zero]
    exact conditional_multiblock_integral_error (l i) hli hki (z i) hp f hε
      (fun w => hN (∑ j, l i j) (k i) hNi hFi (z i) w hz)
  have hSum := hDiff.add hLim
  rw [zero_add] at hSum
  exact hSum.congr' (Eventually.of_forall fun i => sub_add_cancel (A i) (B i))

end WP.V5.Brownian.BC.OrdinaryOffspring
