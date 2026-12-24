import Papers.WP.Proof.Geometry.PointedSamplingPolish
import Papers.WP.Proof.Geometry.Sampling.Glue

/-! The empirical class is a contraction of the full rooted sample matrix. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

attribute [local instance] probabilityClassMetric

def empiricalSpace (X : PolishPointedProbability) (p : ℕ → Support X) (n : ℕ) :
    PolishPointedProbability :=
  ⟨⟨X,X.metric,X.measurable,X.borel,X.root,(empirical (Subtype.val ∘ p) n).toMeasure⟩,
    X.complete,X.secondCountable,(empirical (Subtype.val ∘ p) n).property⟩

def empiricalClass (X : PolishPointedProbability) (p : ℕ → Support X) (n : ℕ) :
    PointedProbabilityClass := toPointedProbabilityClass (empiricalSpace X p n)

private theorem empirical_LP {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (a b : ℕ → Z) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < n + 1, dist (a i) (b i) ≤ r) :
    levyProkhorovDist (empirical a n).toMeasure (empirical b n).toMeasure ≤ r := by
  apply levyProkhorovDist_le_of_forall_le _ _ hr
  intro ε B hε _
  apply le_add_right
  simp only [empirical,ProbabilityMeasure.toMeasure,Measure.smul_apply,Measure.finsetSum_apply,
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply Finset.sum_le_sum
  intro i hi
  by_cases hb : a i ∈ B
  · have hi' : b i ∈ thickening ε B :=
      mem_thickening_iff.mpr ⟨a i,hb,(dist_comm _ _).trans_lt
        ((h i (Finset.mem_range.mp hi)).trans_lt hε)⟩
    rw [Measure.dirac_apply_of_mem hb,Measure.dirac_apply_of_mem hi']
  · simp [Measure.dirac_apply,Set.indicator,hb]

theorem empirical_class_limit (X : PolishPointedProbability) (p : ℕ → Support X)
    (hp : Tendsto (empirical p) atTop (𝓝 (supportLaw X))) :
    Tendsto (empiricalClass X p) atTop (𝓝 (toPointedProbabilityClass X)) := by
  let μ : ProbabilityMeasure X := ⟨X.measure, X.probability⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (continuous_subtype_val : Continuous (Subtype.val : Support X → X))
  have he : (supportLaw X).map Subtype.val = μ := Subtype.ext (supportLaw_map X)
  simp only [empirical_map p _ _ measurable_subtype_coe, he] at hmap
  have hLP := tendsto_iff_dist_tendsto_zero.mp
    ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ).comp hmap)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hLP
  intro n
  rw [empiricalClass,probability_class_metric_dist,representative_dist]
  have H := gp_le_ambient (empiricalSpace X p n) X (id : X → X) id isometry_id isometry_id
  change _ ≤ dist X.root X.root + levyProkhorovDist
      ((empirical (Subtype.val ∘ p) n).toMeasure.map id) (X.measure.map id) at H
  rw [Measure.map_id,Measure.map_id] at H
  rw [dist_self,zero_add] at H
  exact H

private theorem empirical_class_aux (X Y : PolishPointedProbability)
    (p : ℕ → Support X) (q : ℕ → Support Y) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hd : dist (prefixMatrix X (n + 1) p) (prefixMatrix Y (n + 1) q) ≤ 2 * r) :
    dist (empiricalClass X p n) (empiricalClass Y q n) ≤ 2 * r := by
  obtain ⟨m,hm,h⟩ := couple_centers X Y (samplePrefix X (n+1) p) (samplePrefix Y (n+1) q) hr hd
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel _ instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun t => @borel (X ⊕ Y) t) (sum_topology X Y m hm).symm⟩
  let l : X → X ⊕ Y := Sum.inl
  let j : Y → X ⊕ Y := Sum.inr
  let f := Subtype.val ∘ p
  let g := Subtype.val ∘ q
  have hl : Isometry l := hm.1
  have hj : Isometry j := hm.2
  have hdist (i : ℕ) (hi : i < n+1) : dist ((l ∘ f) i) ((j ∘ g) i) ≤ r :=
    le_of_eq (h.2 ⟨i,hi⟩)
  have hP := empirical_LP (l ∘ f) (j ∘ g) n hr.le hdist
  rw [← empirical_map f n l hl.continuous.measurable,
    ← empirical_map g n j hj.continuous.measurable,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map] at hP
  rw [empiricalClass,empiricalClass,probability_class_metric_dist,representative_dist]
  unfold compactGP
  refine le_trans (csInf_le ?_ ⟨m,hm,rfl⟩) ?_
  · refine ⟨0,?_⟩
    rintro _ ⟨M,_,rfl⟩
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  · change dist (l X.root) (j Y.root) +
      levyProkhorovDist ((empirical f n).toMeasure.map l) ((empirical g n).toMeasure.map j) ≤ _
    have he : dist (l X.root) (j Y.root) = r := h.1
    rw [he, two_mul]
    exact add_le_add le_rfl hP

theorem empirical_class_dist (X Y : PolishPointedProbability)
    (p : ℕ → Support X) (q : ℕ → Support Y) (n : ℕ) :
    dist (empiricalClass X p n) (empiricalClass Y q n) ≤
      dist (prefixMatrix X (n + 1) p) (prefixMatrix Y (n + 1) q) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := (dist (prefixMatrix X (n+1) p) (prefixMatrix Y (n+1) q)+ε)/2
  have hr : 0 < r := by unfold r; positivity
  have he : 2 * r = dist (prefixMatrix X (n+1) p) (prefixMatrix Y (n+1) q)+ε := by
    unfold r
    ring
  rw [← he]
  exact empirical_class_aux X Y p q n hr (by rw [he]; exact le_add_of_nonneg_right hε.le)

end WP.V5.MeasuredGeometry.Sampling
