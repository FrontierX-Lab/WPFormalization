import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerFiniteIdentification
import Mathlib.MeasureTheory.Measure.Tight

/-! The eventually admissible original bridge laws form a tight family of probabilities. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

private theorem actualMarkedBridgeArityPath_probability {n : ℕ} {z : ℤ × ℤ}
    (h : 0 < actualMarkedBridgePointMass n z) :
    IsProbabilityMeasure (actualMarkedBridgeArityPathLaw n z) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_actualMarkedWordArityPath n).aemeasurable).2
    (actualMarkedBridgeConditioned_probability h)

/-- Package the original laws in the weak topology. Inadmissible early endpoints use a
probability of choice, and all sufficiently late admissible endpoints use the original law. -/
def actualMarkedBridgeArityProbability (p : ProbabilityMeasure ArityPath)
    (n : ℕ) (z : ℤ × ℤ) : ProbabilityMeasure ArityPath :=
  if h : 0 < actualMarkedBridgePointMass n z then
    ⟨actualMarkedBridgeArityPathLaw n z, actualMarkedBridgeArityPath_probability h⟩
  else p

theorem actualMarkedBridgeArityProbability_eventually_eq (p : ProbabilityMeasure ArityPath)
    (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, (actualMarkedBridgeArityProbability p n (z n) : Measure ArityPath) =
      actualMarkedBridgeArityPathLaw n (z n) := by
  let K := insert d (range fun n => actualMarkedBridgeScaledEndpoint n (z n))
  have hK : IsCompact K := hz.isCompact_insert_range
  obtain ⟨c, hc, h⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK ⟨d, mem_insert _ _⟩
  filter_upwards [h] with n hn
  have hPos := hc.trans_le (hn (z n) (mem_insert_of_mem _ (mem_range_self n)))
  have hp : 0 < actualMarkedBridgePointMass n (z n) :=
    pos_of_mul_pos_right hPos (Nat.cast_nonneg n)
  simp [actualMarkedBridgeArityProbability, hp]

theorem actualMarkedBridgeArityProbability_tight (p : ProbabilityMeasure ArityPath)
    (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d)) :
    IsTightMeasureSet (range fun n => (actualMarkedBridgeArityProbability p n (z n) :
      Measure ArityPath)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let K := insert d (range fun n => actualMarkedBridgeScaledEndpoint n (z n))
  obtain ⟨M, hM, hEv⟩ :=
    actualMarkedBridgeArityPathLaw_eventually_tight hz.isCompact_insert_range
      (show K.Nonempty from ⟨d, mem_insert _ _⟩) ε hε
  have hTail : ∀ᶠ n in atTop,
      (actualMarkedBridgeArityProbability p n (z n) : Measure ArityPath) Mᶜ ≤ ε := by
    filter_upwards [hEv, actualMarkedBridgeArityProbability_eventually_eq p z hz] with n h eq
    rw [eq]
    exact h (z n) (mem_insert_of_mem _ (mem_range_self n))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hTail
  have hEarly (i : Fin N) : ∃ C : Set ArityPath, IsCompact C ∧
      (actualMarkedBridgeArityProbability p i (z i) : Measure ArityPath) Cᶜ ≤ ε := by
    have ht := isTightMeasureSet_singleton
      (μ := (actualMarkedBridgeArityProbability p i (z i) : Measure ArityPath))
    obtain ⟨C, hC, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht ε hε
    exact ⟨C, hC, h _ rfl⟩
  choose C hC hbound using hEarly
  refine ⟨M ∪ ⋃ i, C i, hM.union (isCompact_iUnion hC), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact (measure_mono (compl_subset_compl.mpr
      ((subset_iUnion C ⟨n, hn⟩).trans subset_union_right))).trans (hbound ⟨n, hn⟩)
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hn)

end WP.V5.Brownian.BC.OrdinaryOffspring
