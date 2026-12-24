import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.TrajectoryKernel

/-! The actual first-coordinate deletion, on ALL literal finite cylinders. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.FixedStartTail
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep StationaryPath
open WP.V5.Brownian.TerminalDictionary
open WP.Probability.SpineClassicalProposal

lemma measurable_prefix_tail (h : ℕ) : Measurable (Fin.tail : PrefixData (h+1) → PrefixData h) :=
  Measurable.of_eval fun i => measurable_pi_apply i.succ

lemma appendPrefixKernel_tail (h : ℕ) :
    (appendPrefixKernel h (orderedPrefixKernel h)).map Fin.tail=
      (orderedPrefixKernel h).comap nextAngle measurable_nextAngle := by
  apply Kernel.ext
  intro s
  rw [Kernel.map_apply _ (measurable_prefix_tail h),appendPrefixKernel_apply]
  have hm : Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : PrefixData h => s))
    · simpa only [Fin.cons_succ] using (measurable_pi_apply j : Measurable (fun p : PrefixData h => p j))
  rw [Measure.map_map (measurable_prefix_tail h) hm]
  change ((orderedPrefixKernel h) (nextAngle s)).map (fun p : PrefixData h => (Fin.tail (Fin.cons s p : PrefixData (h+1)) : PrefixData h))=_
  simp only [Fin.tail_cons]
  exact Measure.map_id

lemma actual_prefix_tail (h : ℕ) (θ : SpineType) :
    ((orderedPrefixKernel (h+1)) θ).map Fin.tail=
      orderedPrefixKernel h ∘ₘ actualSpineKernel θ := by
  rw [orderedPrefixKernel_succ]
  change (appendPrefixKernel h (orderedPrefixKernel h) ∘ₘ actualStepKernel θ).map Fin.tail=_
  rw [Measure.map_comp _ _ (measurable_prefix_tail h),appendPrefixKernel_tail]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),Measure.bind_apply hA (Kernel.aemeasurable _),
    ←actual_step_nextAngle_map θ]
  exact (lintegral_map ((orderedPrefixKernel h).measurable_coe hA) measurable_nextAngle).symm

end WP.V5.Brownian.BC.FixedStartTail
