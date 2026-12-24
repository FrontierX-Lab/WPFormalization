import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.StepCone
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.OrderedPrefixKernel

noncomputable section
namespace WP.V5.Brownian.BC.RootCone
open Common Common.Followup MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal

def prefixRootCone (h : ℕ) (φ : ℝ) : Set (PrefixData (h+1)) := {p | p 0 ∈ stepCone φ}

theorem measurableSet_prefixRootCone (h : ℕ) (φ : ℝ) : MeasurableSet (prefixRootCone h φ) :=
  (measurableSet_stepCone φ).preimage (measurable_pi_apply 0)

theorem prefix_succ_kernel (h : ℕ) (θ : SpineType) :
    prefixMeasure (h+1) θ.val = (spineStepMeasure θ.val).bind
      (appendPrefixKernel h (orderedPrefixKernel h)) := by
  rw [← orderedPrefixKernel_eq_actual,orderedPrefixKernel_succ,Kernel.comp_apply,actualStepKernel_apply]

theorem prefix_bind_restrict_head (h : ℕ) (θ : ℝ) (A : Set SpineStep) (hA : MeasurableSet A) :
    ((spineStepMeasure θ).bind (appendPrefixKernel h (orderedPrefixKernel h))).restrict {p | p 0 ∈ A} =
      ((spineStepMeasure θ).restrict A).bind (appendPrefixKernel h (orderedPrefixKernel h)) := by
  let K := appendPrefixKernel h (orderedPrefixKernel h)
  have hm := K.measurable
  have hset : {p : PrefixData (h+1) | p 0 ∈ A} = (fun p => p 0) ⁻¹' A := by
    ext p
    rfl
  rw [hset]
  ext B hB
  rw [Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter (hA.preimage (measurable_pi_apply 0))) hm.aemeasurable,
    Measure.bind_apply hB hm.aemeasurable,
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  have hcons : Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) := by
    apply Measurable.of_eval
    intro i
    exact Fin.cases measurable_const (fun j => measurable_pi_apply j) i
  change K s (B ∩ ((fun p : PrefixData (h+1) => p 0) ⁻¹' A)) = A.indicator (fun s => K s B) s
  dsimp only [K]
  rw [appendPrefixKernel_apply,Measure.map_apply hcons (hB.inter (hA.preimage (measurable_pi_apply 0)))]
  by_cases hc : s ∈ A
  · rw [Set.indicator_of_mem hc,appendPrefixKernel_apply,Measure.map_apply hcons hB]
    congr 1
    ext p
    change ((Fin.cons s p) ∈ B ∧ s ∈ A) ↔ (Fin.cons s p) ∈ B
    exact and_iff_left hc
  · rw [Set.indicator_of_notMem hc]
    have he : (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) ⁻¹' (B ∩ ((fun p : PrefixData (h+1) => p 0) ⁻¹' A)) = ∅ := by
      ext p
      change ((Fin.cons s p) ∈ B ∧ s ∈ A) ↔ False
      simp only [hc,and_false]
    rw [he,measure_empty]

theorem prefix_bind_restrict (h : ℕ) (θ φ : ℝ) :
    ((spineStepMeasure θ).bind (appendPrefixKernel h (orderedPrefixKernel h))).restrict (prefixRootCone h φ) =
      ((spineStepMeasure θ).restrict (stepCone φ)).bind (appendPrefixKernel h (orderedPrefixKernel h)) :=
  prefix_bind_restrict_head h θ (stepCone φ) (measurableSet_stepCone φ)

/-- Exact initial-root restriction for EVERY actual full cylinder. This is
an H-ratio identity on the original Markov law, not a new child-law field. -/
theorem prefixMeasure_restrict_root_cone (h : ℕ) (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    (prefixMeasure (h+1) θ.val).restrict (prefixRootCone h φ.val) =
      coneFactor θ.val φ.val • prefixMeasure (h+1) φ.val := by
  rw [prefix_succ_kernel, prefix_bind_restrict,spineStepMeasure_restrict_cone θ φ hθφ,
    Measure.bind_smul _ _ (appendPrefixKernel h (orderedPrefixKernel h)).measurable.aemeasurable,
    ← prefix_succ_kernel]

end WP.V5.Brownian.BC.RootCone
