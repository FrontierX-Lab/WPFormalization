import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityReadoutContinuity
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Finite-dimensional limits for the original continuous arity bridge at fixed times. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)
private abbrev ArityValues (r : ℕ) := EuclideanSpace ℝ (Fin r)

local instance finiteDimArityReadoutMeasurable : MeasurableSpace ArityPath := borel ArityPath
local instance finiteDimArityReadoutBorel : BorelSpace ArityPath := ⟨rfl⟩

/-- Form original traversal values cumulatively from the vector of block increments. -/
def actualMarkedBridgeArityBlockValues {r : ℕ} (a : Fin r → ℝ) (x : BlockEndpoints r) :
    ArityValues r :=
  WithLp.toLp 2 fun j => ∑ b ∈ Finset.Iio j, a b * x b 0

theorem continuous_actualMarkedBridgeArityBlockValues {r : ℕ} :
    Continuous (Function.uncurry (actualMarkedBridgeArityBlockValues (r := r))) := by
  unfold Function.uncurry actualMarkedBridgeArityBlockValues
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).comp
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro b _
  exact ((continuous_apply b).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) b).comp continuous_snd))

private theorem endpointlaw_moving_readout {r : ℕ} {μ : ℕ → ProbabilityMeasure (BlockEndpoints r)}
    {ν : ProbabilityMeasure (BlockEndpoints r)} (hμ : Tendsto μ atTop (𝓝 ν))
    {a : ℕ → Fin r → ℝ} {a₀ : Fin r → ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun i => (μ i).map (actualMarkedBridgeArityBlockValues (a i))) atTop
      (𝓝 (ν.map (actualMarkedBridgeArityBlockValues a₀))) := by
  have hDirac := continuous_diracProba.continuousAt.tendsto.comp ha
  have hProd := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDirac.prodMk_nhds hμ)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd
    continuous_actualMarkedBridgeArityBlockValues
  have hEq (b : Fin r → ℝ) (p : ProbabilityMeasure (BlockEndpoints r)) :
      ((diracProba b).prod p).map (Function.uncurry actualMarkedBridgeArityBlockValues) =
        p.map (actualMarkedBridgeArityBlockValues b) := by
    apply Subtype.ext
    change ((Measure.dirac b).prod (p : Measure (BlockEndpoints r))).map
      (Function.uncurry actualMarkedBridgeArityBlockValues) =
        (p : Measure (BlockEndpoints r)).map (actualMarkedBridgeArityBlockValues b)
    rw [Measure.dirac_prod, Measure.map_map continuous_actualMarkedBridgeArityBlockValues.measurable
      measurable_prodMk_left]
    rfl
  simpa only [Function.comp_apply, hEq] using h

/-- At prescribed limits of the actual grid times, all finite-dimensional continuous traversal
tests converge to the corresponding cumulative readout of the original Gaussian block law. -/
theorem actualMarkedBridgeArityPath_finite_dimensional_limit {r : ℕ} (hr : 0 < r)
    (l : ℕ → Fin r → ℕ) (k : ℕ → ℕ) (z : ℕ → ℤ × ℤ)
    (p₀ : MarkedBridgeMultiblockParameters r) (hp₀ : 0 ≤ p₀.1)
    (hPos : ∀ i, 0 < actualMarkedBridgePointMass ((∑ j, l i j) + k i) (z i))
    (hl : ∀ j, Tendsto (fun i => l i j) atTop atTop) (hk : Tendsto k atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hFrac : ∀ᶠ i in atTop, δ * (((∑ j, l i j) + k i : ℕ) : ℝ) ≤ (k i : ℝ))
    (hPar : Tendsto (fun i => actualMarkedBridgeMultiblockParameters (l i) (k i) (z i))
      atTop (𝓝 p₀))
    (a₀ : Fin r → ℝ) (ha : Tendsto (fun i j => Real.sqrt (l i j : ℝ) /
      Real.sqrt (((∑ b, l i b) + k i : ℕ) : ℝ)) atTop (𝓝 a₀))
    (t₀ : Fin r → ArityTime) (ht : Tendsto (fun i j =>
      actualMarkedBridgeBlockTime (l i) ((∑ b, l i b) + k i) (Nat.le_add_right _ _) j)
        atTop (𝓝 t₀))
    (f : ArityValues r →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f (actualMarkedBridgeArityEvaluation t₀ x)
      ∂actualMarkedBridgeArityPathLaw ((∑ j, l i j) + k i) (z i)) atTop
        (𝓝 (∫ x, f (actualMarkedBridgeArityBlockValues a₀ x)
          ∂actualMarkedBridgeGaussianMultiblockMeasure p₀)) := by
  let n (i : ℕ) := (∑ j, l i j) + k i
  let a (i : ℕ) (j : Fin r) := Real.sqrt (l i j : ℝ) / Real.sqrt (n i : ℝ)
  let t (i : ℕ) (j : Fin r) := actualMarkedBridgeBlockTime (l i) (n i) (Nat.le_add_right _ _) j
  let A (v : Fin r → ArityTime) (i : ℕ) :=
    ∫ x, f (actualMarkedBridgeArityEvaluation v x) ∂actualMarkedBridgeArityPathLaw (n i) (z i)
  obtain ⟨ν, hν, hμ⟩ :=
    actualMarkedBridgeConditionedMultiblockLaw_tendsto l k z p₀ hp₀ hPos hl hk δ hδ hFrac hPar
  have hGrid := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (endpointlaw_moving_readout hμ ha) f
  have hInt (v : Fin r → ℝ) (p : ProbabilityMeasure (BlockEndpoints r)) :
      (∫ x, f x ∂(p.map (actualMarkedBridgeArityBlockValues v) : Measure (ArityValues r))) =
        ∫ x, f (actualMarkedBridgeArityBlockValues v x) ∂(p : Measure (BlockEndpoints r)) := by
    have hm : Continuous (actualMarkedBridgeArityBlockValues v) :=
      continuous_actualMarkedBridgeArityBlockValues.comp (continuous_const.prodMk continuous_id)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  simp only [hInt, hν] at hGrid
  have hLpos : ∀ᶠ i in atTop, ∀ j, 0 < l i j :=
    eventually_all.mpr (fun j => (hl j).eventually (eventually_gt_atTop (0 : ℕ)))
  have hAtGrid : Tendsto (fun i => A (t i) i) atTop
      (𝓝 (∫ x, f (actualMarkedBridgeArityBlockValues a₀ x)
        ∂actualMarkedBridgeGaussianMultiblockMeasure p₀)) := by
    apply hGrid.congr'
    filter_upwards [hLpos] with i hi
    let m := ∑ j, l i j
    have hM : 0 < m := (hi ⟨0, hr⟩).trans_le
      (Finset.single_le_sum (fun b _ => Nat.zero_le (l i b)) (Finset.mem_univ _))
    let u (x : Fin (n i) → ℕ × ℕ) :=
      actualMarkedWordMultiblockEndpoints (l i) (actualMarkedWordPartition m (k i) x).1
    have hm : Measurable u := measurable_of_countable _
    change (∫ x, f (actualMarkedBridgeArityBlockValues (a i) x)
      ∂(actualMarkedBridgeConditioned (n i) (z i)).map u) = _
    have hRead : Continuous (actualMarkedBridgeArityBlockValues (a i)) :=
      continuous_actualMarkedBridgeArityBlockValues.comp (continuous_const.prodMk continuous_id)
    have hComp : Continuous (fun y => f (actualMarkedBridgeArityBlockValues (a i) y)) :=
      f.continuous.comp hRead
    rw [integral_map hm.aemeasurable hComp.measurable.aestronglyMeasurable]
    unfold A actualMarkedBridgeArityPathLaw
    have hEval : Continuous (fun y => actualMarkedBridgeArityEvaluation (t i) y) :=
      continuous_actualMarkedBridgeArityEvaluation.comp (continuous_const.prodMk continuous_id)
    have hEvalF : Continuous (fun y => f (actualMarkedBridgeArityEvaluation (t i) y)) :=
      f.continuous.comp hEval
    rw [integral_map (measurable_actualMarkedWordArityPath (n i)).aemeasurable
      hEvalF.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    congr 1
    apply PiLp.ext
    intro j
    exact (actualMarkedWordArityPath_at_prefix_block (l i) hi hM y j).symm
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left (k i) (∑ j, l i j)) hk
  have hz : Tendsto (fun i => actualMarkedBridgeScaledEndpoint (n i) (z i))
      atTop (𝓝 p₀.2.2.2) := continuous_snd.snd.snd.continuousAt.tendsto.comp hPar
  have hErr := actualMarkedBridgeArityEvaluation_moving_time_error n z hn hz ht f
  have hDiff := hAtGrid.sub hErr
  rw [sub_zero] at hDiff
  exact hDiff.congr' (Eventually.of_forall fun i => by
    change A (t i) i - (A (t i) i - A t₀ i) = A t₀ i
    ring)

end WP.V5.Brownian.BC.OrdinaryOffspring
