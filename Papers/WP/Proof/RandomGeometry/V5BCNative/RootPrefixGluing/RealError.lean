import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.Marginals

/-! Actual probability bound for the union of root mismatch and child-prefix
mismatch, with the real cemetery and the SAME infinite-root residual mean. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory

lemma kernel_real_event_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ]
    (E : Set B) (hE : MeasurableSet E) : Integrable (fun a => (κ a).real E) μ := by
  have hm : Measurable (fun a => κ a E) := (Measure.measurable_coe hE).comp κ.measurable
  refine (integrable_const (1 : ℝ)).mono' hm.ennreal_toReal.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

lemma real_comp_event {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : Kernel A B) [IsMarkovKernel κ]
    (E : Set B) (hE : MeasurableSet E) :
    (κ ∘ₘ μ).real E=∫ a, (κ a).real E ∂μ := by
  rw [measureReal_def,Measure.bind_apply hE κ.measurable.aemeasurable]
  exact (integral_toReal ((Measure.measurable_coe hE).comp κ.measurable).aemeasurable
    (Eventually.of_forall (fun a => measure_lt_top (κ a) E))).symm

variable (G : Kernel CompleteWithCemetery (MarkedCemetery × Spine halfType.val)) [IsMarkovKernel G]

open _root_.Classical in
lemma joinedKernel_error_cases (h : ℕ) (p : RootPair) :
    (joinedKernel G p).real (combinedMismatch h)=
      if p.1≠p.2 then 1 else (G p.1).real (taggedMismatch halfType h) := by
  have hm : Measurable (fun q : MarkedCemetery × Spine halfType.val =>
      ((p.1,q.1),(p.2,q.2))) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  rw [joinedKernel_eq_map,measureReal_def,
    Measure.map_apply hm (measurableSet_combinedMismatch h)]
  by_cases hp : p.1≠p.2
  · rw [ite_eq_left hp]
    have he : (fun q : MarkedCemetery × Spine halfType.val => ((p.1,q.1),(p.2,q.2))) ⁻¹'
        combinedMismatch h=univ := by
      ext q
      change (p.1≠p.2 ∨ taggedPrefix h q.1≠sourcePrefix halfType h q.2) ↔ True
      exact iff_true_intro (Or.inl hp)
    rw [he,measure_univ]
    norm_num
  · rw [ite_eq_right hp]
    have he : (fun q : MarkedCemetery × Spine halfType.val => ((p.1,q.1),(p.2,q.2))) ⁻¹'
        combinedMismatch h=taggedMismatch halfType h := by
      ext q
      change (p.1≠p.2 ∨ taggedPrefix h q.1≠sourcePrefix halfType h q.2) ↔
        taggedPrefix h q.1≠sourcePrefix halfType h q.2
      exact or_iff_right hp
    rw [he,measureReal_def]

lemma joinedKernel_error_bound (n h : ℕ)
    (herr : ∀ q : CompleteWithCemetery,
      (G q).real (taggedMismatch halfType h)=rootCost n h q) (p : RootPair) :
    (joinedKernel G p).real (combinedMismatch h) ≤
      {p : RootPair | p.1≠p.2}.indicator (fun _ => (1 : ℝ)) p+rootCost n h p.2 := by
  rw [joinedKernel_error_cases]
  by_cases hp : p.1≠p.2
  · rw [ite_eq_left hp,Set.indicator_of_mem hp]
    exact le_add_of_nonneg_right (rootCost_unit_bounds n h p.2).1
  · rw [ite_eq_right hp,Set.indicator_of_notMem hp,herr,not_ne_iff.mp hp,zero_add]

/-- Actual union error is at most root TV plus the SAME true residual
prefix mean of the infinite complete-root law. No independence between
finite decoration and its actual child is assumed. -/
theorem actual_joined_error_bound (n h : ℕ)
    (herr : ∀ q : CompleteWithCemetery,
      (G q).real (taggedMismatch halfType h)=rootCost n h q)
    (R : Measure RootPair) [IsProbabilityMeasure R]
    (hsnd : R.map Prod.snd=infiniteCompleteDecorationLaw.map Sum.inr) :
    (joinedMeasure G R).real (combinedMismatch h) ≤
      R.real {p : RootPair | p.1≠p.2}+residualPrefixError (fun _ => h) n := by
  have hD : MeasurableSet {p : RootPair | p.1≠p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hi := kernel_real_event_integrable R (joinedKernel G) _ (measurableSet_combinedMismatch h)
  have hI : Integrable ({p : RootPair | p.1≠p.2}.indicator (fun _ => (1 : ℝ))) R :=
    (integrable_const (1 : ℝ)).indicator hD
  have hcost : Integrable (fun p : RootPair => rootCost n h p.2) R := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_rootCost n h).comp measurable_snd).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (rootCost_unit_bounds n h p.2).1]
      exact (rootCost_unit_bounds n h p.2).2)
  have hb := integral_mono hi (hI.add hcost) (joinedKernel_error_bound G n h herr)
  simp only [Pi.add_apply] at hb
  have hi1 : integral (μ := R) ({p : RootPair | p.1≠p.2}.indicator (fun _ => (1 : ℝ)))=
      R.real {p : RootPair | p.1≠p.2} := by
    simpa only [smul_eq_mul,mul_one] using (integral_indicator_const (μ := R) (1 : ℝ) hD)
  rw [integral_add hI hcost,hi1] at hb
  have hc : integral (μ := R) (fun p : RootPair => rootCost n h p.2)=residualPrefixError (fun _ => h) n := by
    rw [←integral_map measurable_snd.aemeasurable (measurable_rootCost n h).aestronglyMeasurable,
      hsnd,integral_map measurable_inr.aemeasurable (measurable_rootCost n h).aestronglyMeasurable]
    rfl
  rw [hc] at hb
  rw [joinedMeasure,real_comp_event _ _ _ (measurableSet_combinedMismatch h)]
  exact hb

end WP.V5.Brownian.BC.RootPrefixGluing
