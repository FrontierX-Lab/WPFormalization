import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockWeakLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The conditional finite-block limit as an actual probability measure. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem weight_nonneg {r : ℕ} (p : MarkedBridgeMultiblockParameters r)
    (hp : 0 ≤ p.1) (x : BlockEndpoints r) :
    0 ≤ actualMarkedBridgeGaussianMultiblockWeight p x := by
  unfold actualMarkedBridgeGaussianMultiblockWeight actualMarkedBridgeGaussianPrefixWeight
    actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

/-- The Gaussian multi-block measure with the actual terminal likelihood density. -/
def actualMarkedBridgeGaussianMultiblockMeasure {r : ℕ} (p : MarkedBridgeMultiblockParameters r) :
    Measure (BlockEndpoints r) :=
  (actualMarkedBridgeMultiblockGaussianLaw r : Measure (BlockEndpoints r)).withDensity
    (fun x => ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight p x))

/-- The exact conditional law of the actual block endpoint vector. -/
def actualMarkedBridgeConditionedMultiblockLaw {r : ℕ} (l : Fin r → ℕ)
    (k : ℕ) (z : ℤ × ℤ) (hp : 0 < actualMarkedBridgePointMass ((∑ j, l j) + k) z) :
    ProbabilityMeasure (BlockEndpoints r) :=
  letI : IsProbabilityMeasure (actualMarkedBridgeConditioned ((∑ j, l j) + k) z) :=
    actualMarkedBridgeConditioned_probability hp
  ⟨(actualMarkedBridgeConditioned ((∑ j, l j) + k) z).map
      (fun x => actualMarkedWordMultiblockEndpoints l (actualMarkedWordPartition (∑ j, l j) k x).1),
    inferInstance⟩

private theorem multiblockTest_apply {r : ℕ} (p : MarkedBridgeMultiblockParameters r)
    (f : BlockEndpoints r →ᵇ ℝ) (x : BlockEndpoints r) :
    actualMarkedBridgeGaussianMultiblockTest p f x =
      actualMarkedBridgeGaussianMultiblockWeight p x * f x := rfl

private theorem measurable_weight {r : ℕ} (p : MarkedBridgeMultiblockParameters r) :
    Measurable (actualMarkedBridgeGaussianMultiblockWeight p) := by
  have h : Continuous (actualMarkedBridgeGaussianMultiblockTest p (1 : BlockEndpoints r →ᵇ ℝ)) :=
    BoundedContinuousFunction.continuous _
  have hEq : actualMarkedBridgeGaussianMultiblockWeight p =
      actualMarkedBridgeGaussianMultiblockTest p (1 : BlockEndpoints r →ᵇ ℝ) := by
    funext x
    simp [multiblockTest_apply]
  rw [hEq]
  exact h.measurable

/-- Gaussian likelihood weighting agrees with integration against the true limiting measure. -/
theorem actualMarkedBridgeGaussianMultiblockMeasure_integral {r : ℕ}
    (p : MarkedBridgeMultiblockParameters r) (hp : 0 ≤ p.1) (f : BlockEndpoints r →ᵇ ℝ) :
    (∫ x, f x ∂actualMarkedBridgeGaussianMultiblockMeasure p) =
      ∫ x, actualMarkedBridgeGaussianMultiblockTest p f x
        ∂(actualMarkedBridgeMultiblockGaussianLaw r : Measure (BlockEndpoints r)) := by
  rw [actualMarkedBridgeGaussianMultiblockMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_weight p).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg p hp _), smul_eq_mul, multiblockTest_apply]

/-- For a physically attained limiting split, the Gaussian likelihood has total mass one and
the actual conditional block probability laws converge weakly to that measure. -/
theorem actualMarkedBridgeConditionedMultiblockLaw_tendsto {r : ℕ}
    (l : ℕ → Fin r → ℕ) (k : ℕ → ℕ) (z : ℕ → ℤ × ℤ)
    (p₀ : MarkedBridgeMultiblockParameters r) (hp₀ : 0 ≤ p₀.1)
    (hPos : ∀ i, 0 < actualMarkedBridgePointMass ((∑ j, l i j) + k i) (z i))
    (hl : ∀ j, Tendsto (fun i => l i j) atTop atTop) (hk : Tendsto k atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hFrac : ∀ᶠ i in atTop, δ * (((∑ j, l i j) + k i : ℕ) : ℝ) ≤ (k i : ℝ))
    (hPar : Tendsto (fun i => actualMarkedBridgeMultiblockParameters (l i) (k i) (z i))
      atTop (𝓝 p₀)) :
    ∃ ν : ProbabilityMeasure (BlockEndpoints r),
      (ν : Measure (BlockEndpoints r)) = actualMarkedBridgeGaussianMultiblockMeasure p₀ ∧
      Tendsto (fun i => actualMarkedBridgeConditionedMultiblockLaw (l i) (k i) (z i) (hPos i))
        atTop (𝓝 ν) := by
  let μ i := actualMarkedBridgeConditionedMultiblockLaw (l i) (k i) (z i) (hPos i)
  let ν := actualMarkedBridgeGaussianMultiblockMeasure p₀
  have hAll (f : BlockEndpoints r →ᵇ ℝ) :
      Tendsto (fun i => ∫ x, f x ∂(μ i : Measure (BlockEndpoints r))) atTop
        (𝓝 (∫ x, f x ∂ν)) := by
    rw [actualMarkedBridgeGaussianMultiblockMeasure_integral p₀ hp₀ f]
    apply (actualMarkedBridgeConditioned_multiblock_weak_limit l k z p₀ hl hk δ hδ hFrac hPar
      f).congr'
    filter_upwards with i
    change _ = ∫ x, f x ∂(actualMarkedBridgeConditioned ((∑ j, l i j) + k i) (z i)).map
      (fun x => actualMarkedWordMultiblockEndpoints (l i) (actualMarkedWordPartition
        (∑ j, l i j) (k i) x).1)
    exact (integral_map (measurable_of_countable _).aemeasurable
      f.continuous.measurable.aestronglyMeasurable).symm
  have hOne : ν.real univ = 1 := by
    have h := hAll (1 : BlockEndpoints r →ᵇ ℝ)
    change Tendsto (fun i => ∫ _ : BlockEndpoints r, (1 : ℝ)
      ∂(μ i : Measure (BlockEndpoints r))) atTop (𝓝 (∫ _ : BlockEndpoints r, (1 : ℝ) ∂ν)) at h
    simp only [integral_const, smul_eq_mul, mul_one,
      probReal_univ] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let νP : ProbabilityMeasure (BlockEndpoints r) :=
    ⟨ν, isProbabilityMeasure_iff_real.mpr hOne⟩
  exact ⟨νP, rfl, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hAll⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
