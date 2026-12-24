import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalCenteredMoment
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalKestenLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenLaw
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! The ordinary black Kesten durations are genuine physical cut gaps.
Their law and mean use the actual marked roots of the original spine. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common FixedCutProduct SourceConstruction RootCone

/-- At the true first angular cut the same physical length is the elapsed
number of steps, and the continuing trajectory starts at that time. -/
theorem originalBlackKestenStep_physicalDuration (ω : Trajectory) (h : ℕ)
    (hω : ω ∈ earliestCutEvent h) :
    actualBlackMutantPhysicalEdgeLength (originalBlackKestenStep ω).1.1 = h + 1 ∧
      (originalBlackKestenStep ω).2 = shiftBy (h + 1) ω := by
  unfold originalBlackKestenStep
  rw [originalFirstCutReadout_of_earliest ω h hω]
  exact ⟨actualBlackMutantPhysicalEdgeLength_at_firstCut _, rfl⟩

/-- Real durations of the original successive black Kesten blocks. -/
def originalBlackKestenPhysicalDuration (ω : Trajectory) (n : ℕ) : ℝ :=
  actualBlackMutantPhysicalEdgeLength (originalBlackKestenSpineAt n ω).1

private def blockDuration (d : OriginalBlackKestenDecoration) : ℝ :=
  actualBlackMutantPhysicalEdgeLength d.1

private theorem measurable_blockDuration : Measurable blockDuration :=
  ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
    measurable_actualBlackMutantPhysicalEdgeLength).comp measurable_fst

private theorem measurable_originalBlackKestenPhysicalDuration :
    Measurable originalBlackKestenPhysicalDuration :=
  measurable_pi_iff.mpr (fun n =>
    measurable_blockDuration.comp (measurable_originalBlackKestenSpineAt n))

/-- The true physical cut gaps of the original half-type spine have the
product of the actual black-root physical length law. -/
theorem originalBlackKestenPhysicalDuration_product (T : ClassicalSpineSource halfType) :
    (sourceTrajectoryLaw halfType T).map originalBlackKestenPhysicalDuration =
      Measure.infinitePi (fun _ : ℕ => blackMutantRootMeasure.map
        (fun d : BlackMutantRootSeed => (actualBlackMutantPhysicalEdgeLength d : ℝ))) := by
  let _ := originalBlackKestenRootAndSides_probability
  let f (ds : ℕ → OriginalBlackKestenDecoration) (n : ℕ) := blockDuration (ds n)
  have hf : Measurable f := measurable_pi_iff.mpr (fun n =>
    measurable_blockDuration.comp (measurable_pi_apply n))
  change (sourceTrajectoryLaw halfType T).map (f ∘ originalBlackKestenSpineReadout) = _
  rw [← Measure.map_map hf measurable_originalBlackKestenSpineReadout,
    original_halfType_blackKesten_identification T]
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => originalBlackKestenRootAndSides)
    (fun _ : ℕ => measurable_blockDuration)]
  congr 1
  funext i
  let g (d : BlackMutantRootSeed) : ℝ := actualBlackMutantPhysicalEdgeLength d
  have hg : Measurable g :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      measurable_actualBlackMutantPhysicalEdgeLength
  change originalBlackKestenRootAndSides.map (g ∘ Prod.fst) = blackMutantRootMeasure.map g
  rw [← Measure.map_map hg measurable_fst, originalBlackKestenRootAndSides_map_fst]

private theorem originalBlackMutantPhysicalDuration_integrable :
    Integrable (fun d : BlackMutantRootSeed => (actualBlackMutantPhysicalEdgeLength d : ℝ))
      blackMutantRootMeasure := by
  let g (d : BlackMutantRootSeed) : ℝ := actualBlackMutantPhysicalEdgeLength d
  have hg : Measurable g :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      measurable_actualBlackMutantPhysicalEdgeLength
  obtain ⟨δ, hδ, hFinite⟩ := actualBlackMutantPhysicalEdgeLength_exponential_moment
  have he : Measurable (fun d => Real.exp (δ * g d)) := (measurable_const.mul hg).exp
  have hE : Integrable (fun d => Real.exp (δ * g d)) blackMutantRootMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp hFinite
  apply (hE.div_const δ).mono_nonneg hg.aestronglyMeasurable
  · exact Eventually.of_forall fun d => Nat.cast_nonneg _
  · apply Eventually.of_forall
    intro d
    apply (le_div_iff₀ hδ).mpr
    nlinarith [Real.add_one_le_exp (δ * g d)]

/-- Sample means of the true original black-spine physical gaps converge
to the native size-biased black-root physical length mean. -/
theorem originalBlackKestenPhysicalDuration_strongLaw (T : ClassicalSpineSource halfType) :
    ∀ᵐ ω ∂sourceTrajectoryLaw halfType T,
      Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range n, originalBlackKestenPhysicalDuration ω j) / (n : ℝ))
        atTop (𝓝 actualBlackMutantPhysicalLengthMean) := by
  let ν := sourceTrajectoryLaw halfType T
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr T.isProbability
  let _ := original_blackMutantRootMeasure_probability
  let g (d : BlackMutantRootSeed) : ℝ := actualBlackMutantPhysicalEdgeLength d
  let X (j : ℕ) (ω : Trajectory) := originalBlackKestenPhysicalDuration ω j
  have hg : Measurable g :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      measurable_actualBlackMutantPhysicalEdgeLength
  have hX (j : ℕ) : Measurable (X j) :=
    (measurable_pi_apply j).comp measurable_originalBlackKestenPhysicalDuration
  have hMarg (j : ℕ) : ν.map (X j) = blackMutantRootMeasure.map g := by
    change ν.map ((fun x : ℕ → ℝ => x j) ∘ originalBlackKestenPhysicalDuration) = _
    rw [← Measure.map_map (measurable_pi_apply j) measurable_originalBlackKestenPhysicalDuration,
      originalBlackKestenPhysicalDuration_product, Measure.infinitePi_map_eval]
  have hIndep : iIndepFun X ν := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr
    simp_rw [hMarg]
    exact originalBlackKestenPhysicalDuration_product T
  have hSame (j : ℕ) : IdentDistrib (X j) (X 0) ν ν :=
    ⟨(hX j).aemeasurable, (hX 0).aemeasurable, (hMarg j).trans (hMarg 0).symm⟩
  have hId : Integrable (id : ℝ → ℝ) (blackMutantRootMeasure.map g) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hg.aemeasurable).2
      originalBlackMutantPhysicalDuration_integrable
  have hInt : Integrable (X 0) ν := by
    have hX0 : Integrable (id : ℝ → ℝ) (ν.map (X 0)) := (hMarg 0).symm ▸ hId
    exact (integrable_map_measure continuous_id.aestronglyMeasurable
      (hX 0).aemeasurable).mp hX0
  have hMean : (∫ ω, X 0 ω ∂ν) = actualBlackMutantPhysicalLengthMean := by
    change (∫ ω, id (X 0 ω) ∂ν) = _
    rw [← integral_map (hX 0).aemeasurable continuous_id.aestronglyMeasurable, hMarg,
      integral_map hg.aemeasurable continuous_id.aestronglyMeasurable]
    rfl
  have h := strong_law_ae_real X hInt (fun _ _ hne => hIndep.indepFun hne) hSame
  rwa [hMean] at h

end WP.V5.Brownian.BC.OrdinaryOffspring
