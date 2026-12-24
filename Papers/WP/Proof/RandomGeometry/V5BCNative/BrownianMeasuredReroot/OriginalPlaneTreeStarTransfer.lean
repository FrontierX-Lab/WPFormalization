import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarEvent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOuterMap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepExpectation

/-! An aggregate bound on the outer probabilities of the repointed
three-arm events bounds the original expected exceptional count. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem missed_le_star (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) {i n : ℕ} (hi : i < n) :
    observedLaw μ (missed n i) ≤ observedLaw μ (star n i) := by
  obtain ⟨ν, ha, hb, hν⟩ := exists_radial_repointing hφ hμ
  have h₁ : ν.toMeasure.map Prod.fst = observedLaw μ :=
    congrArg ProbabilityMeasure.toMeasure ha
  have h₂ : ν.toMeasure.map Prod.snd = observedLaw μ :=
    congrArg ProbabilityMeasure.toMeasure hb
  rw [← h₁, outer_map_apply _ continuous_fst, ← h₂.trans h₁.symm,
    outer_map_apply _ continuous_snd]
  apply measure_mono_ae
  filter_upwards [hν] with w hw hm
  obtain ⟨hp, hq, G, hG, _⟩ := hw
  exact star_of_missed hG hp hq hi hm

def starMass (μ : ProbabilityMeasure Boltzmann.Triple) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (observedLaw μ).real (star n i)

theorem missedMass_le_starMass (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) (n : ℕ) :
    missedMass (observedLaw μ) n ≤ starMass μ n := by
  refine Finset.sum_le_sum fun i hi => ?_
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (missed_le_star hφ hμ (Finset.mem_range.mp hi))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
