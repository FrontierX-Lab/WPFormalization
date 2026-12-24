import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditionedArityTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCBridgeWeightedWeakConvergence
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Continuous tests of the actual bridge may be evaluated at converging time grids. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

local instance arityReadoutMeasurable : MeasurableSpace ArityPath := borel ArityPath
local instance arityReadoutBorel : BorelSpace ArityPath := ⟨rfl⟩

/-- Read the actual interpolated real path at a finite vector of physical time points. -/
def actualMarkedBridgeArityEvaluation {r : ℕ} (t : Fin r → ArityTime)
    (x : ArityPath) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j => x (t j)

theorem continuous_actualMarkedBridgeArityEvaluation {r : ℕ} :
    Continuous (Function.uncurry (actualMarkedBridgeArityEvaluation (r := r))) := by
  unfold Function.uncurry actualMarkedBridgeArityEvaluation
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).comp
  apply continuous_pi
  intro j
  exact continuous_eval.comp <| continuous_snd.prodMk ((continuous_apply j).comp continuous_fst)

/-- Along converging finite time vectors, a fixed bounded evaluation test varies uniformly on
every compact set of genuine traversal paths. -/
theorem actualMarkedBridgeArityEvaluation_tendstoUniformlyOn {r : ℕ}
    {t : ℕ → Fin r → ArityTime} {t₀ : Fin r → ArityTime} (ht : Tendsto t atTop (𝓝 t₀))
    (f : EuclideanSpace ℝ (Fin r) →ᵇ ℝ) (K : Set ArityPath) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => f (actualMarkedBridgeArityEvaluation (t i) x))
      (fun x => f (actualMarkedBridgeArityEvaluation t₀ x)) atTop K := by
  let F (v : Fin r → ArityTime) : C(ArityPath, ℝ) :=
    ⟨fun x => f (actualMarkedBridgeArityEvaluation v x),
      f.continuous.comp (continuous_actualMarkedBridgeArityEvaluation.comp
        (continuous_const.prodMk continuous_id))⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (f.continuous.comp continuous_actualMarkedBridgeArityEvaluation)
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hF.continuousAt.tendsto.comp ht)) K hK

/-- Under the original exact lattice endpoint law, moving a finite test from grid times to their
limits changes its expectation by a quantity tending to zero. -/
theorem actualMarkedBridgeArityEvaluation_moving_time_error {r : ℕ}
    (n : ℕ → ℕ) (z : ℕ → ℤ × ℤ) (hn : Tendsto n atTop atTop)
    {d₀ : ℝ × ℝ} (hz : Tendsto (fun i => actualMarkedBridgeScaledEndpoint (n i) (z i))
      atTop (𝓝 d₀))
    {t : ℕ → Fin r → ArityTime} {t₀ : Fin r → ArityTime} (ht : Tendsto t atTop (𝓝 t₀))
    (f : EuclideanSpace ℝ (Fin r) →ᵇ ℝ) :
    Tendsto (fun i => (∫ x, f (actualMarkedBridgeArityEvaluation (t i) x)
        ∂actualMarkedBridgeArityPathLaw (n i) (z i)) -
      (∫ x, f (actualMarkedBridgeArityEvaluation t₀ x)
        ∂actualMarkedBridgeArityPathLaw (n i) (z i))) atTop (𝓝 (0 : ℝ)) := by
  let K := insert d₀ (range fun i => actualMarkedBridgeScaledEndpoint (n i) (z i))
  have hK : IsCompact K := hz.isCompact_insert_range
  have hKne : K.Nonempty := insert_nonempty _ _
  have hMem (i : ℕ) : actualMarkedBridgeScaledEndpoint (n i) (z i) ∈ K :=
    mem_insert_of_mem _ (mem_range_self i)
  obtain ⟨c, hc, hLow⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  let C := 2 * ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (3 * C) := div_pos hε (by positivity)
  obtain ⟨L, hL, hLt⟩ := actualMarkedBridgeArityPathLaw_eventually_tight hK hKne
    (ENNReal.ofReal (ε / (3 * C))) (ENNReal.ofReal_pos.mpr hε')
  have hLocal := (Metric.tendstoUniformlyOn_iff.mp
    (actualMarkedBridgeArityEvaluation_tendstoUniformlyOn ht f L hL)) (ε / 3) (by positivity)
  filter_upwards [hn.eventually hLow, hn.eventually hLt, hLocal] with i hlo htight hLocal
  let μ := actualMarkedBridgeArityPathLaw (n i) (z i)
  let A (x : ArityPath) := f (actualMarkedBridgeArityEvaluation (t i) x)
  let B (x : ArityPath) := f (actualMarkedBridgeArityEvaluation t₀ x)
  have hp : 0 < actualMarkedBridgePointMass (n i) (z i) :=
    pos_of_mul_pos_right (hc.trans_le (hlo (z i) (hMem i))) (Nat.cast_nonneg _)
  let : IsProbabilityMeasure (actualMarkedBridgeConditioned (n i) (z i)) :=
    actualMarkedBridgeConditioned_probability hp
  let : IsProbabilityMeasure μ := by unfold μ actualMarkedBridgeArityPathLaw; infer_instance
  have hNorm (x : ArityPath) : ‖A x - B x‖ ≤ C := by
    calc
      _ ≤ ‖A x‖ + ‖B x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ ≤ C := by dsimp [C]; linarith
  have hContinuous (v : Fin r → ArityTime) :
      Continuous (fun x => f (actualMarkedBridgeArityEvaluation v x)) :=
    f.continuous.comp (continuous_actualMarkedBridgeArityEvaluation.comp
      (continuous_const.prodMk continuous_id))
  have hA : Integrable A μ :=
    Integrable.of_bound (hContinuous (t i)).measurable.aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  have hB : Integrable B μ := Integrable.of_bound (hContinuous t₀).measurable.aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  have hIn : ‖∫ x in L, A x - B x ∂μ‖ ≤ ε / 3 := by
    refine (norm_setIntegral_le_of_norm_le_const (C := ε / 3) (measure_lt_top μ L) ?_).trans ?_
    · intro x hx
      have hNear := hLocal x hx
      rw [dist_comm, dist_eq_norm] at hNear
      exact hNear.le
    · calc
        _ ≤ ε / 3 * μ.real univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ L)) (by positivity)
        _ = _ := by simp
  have hOut : ‖∫ x in Lᶜ, A x - B x ∂μ‖ ≤ ε / 3 := by
    have hρ : μ.real Lᶜ ≤ ε / (3 * C) := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hε'.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (htight (z i) (hMem i))
    calc
      _ ≤ C * μ.real Lᶜ :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun x _ => hNorm x)
      _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hρ hC.le
      _ = _ := by field_simp [hC.ne']
  change dist ((∫ x, A x ∂μ) - ∫ x, B x ∂μ) 0 < ε
  have hG : Integrable (fun x => A x - B x) μ := hA.sub hB
  rw [dist_zero_right, ← integral_sub hA hB, ← integral_add_compl hL.isClosed.measurableSet
    hG]
  exact (norm_add_le _ _).trans_lt (by linarith)

end WP.V5.Brownian.BC.OrdinaryOffspring
