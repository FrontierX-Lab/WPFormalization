import Papers.WP.Proof.Geometry.PointedSamplingGluing
import Papers.WP.Proof.Geometry.PointedSamplingTight
import Papers.WP.Proof.Geometry.PointedSamplingSeparable

/-! Completeness and separability of the metric image of the actual rooted probabilities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

open TopologicalSpace

theorem ambient_limit {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompleteSpace Z] [SecondCountableTopology Z] (X : ℕ → PolishPointedProbability)
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (hc : ∀ n, dist (e n (X n).root) (e (n + 1) (X (n + 1)).root) +
      levyProkhorovDist ((X n).measure.map (e n)) ((X (n + 1)).measure.map (e (n + 1))) <
        (1 / 2 : ℝ) ^ n) :
    ∃ Y : PolishPointedProbability, Tendsto
      (fun n => compactGP (X n).toPointedMeasured Y.toPointedMeasured) atTop (𝓝 0) := by
  let μ (n : ℕ) : ProbabilityMeasure Z :=
    ⟨(X n).measure.map (e n), ⟨by
      rw [Measure.map_apply (he n).continuous.measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩⟩
  let x (n : ℕ) := e n (X n).root
  have hx : CauchySeq x := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    rw [one_mul]
    exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hc n).le
  have hμ : CauchySeq (fun n => LevyProkhorov.ofMeasure (μ n)) := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    rw [one_mul]
    exact (le_add_of_nonneg_left dist_nonneg).trans (hc n).le
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨ν,hν⟩ := lp_limit μ hμ
  let Y : PolishPointedProbability :=
    ⟨⟨Z,inferInstance,inferInstance,inferInstance,y,ν⟩,inferInstance,inferInstance,ν.property⟩
  refine ⟨Y,?_⟩
  have ht := (tendsto_iff_dist_tendsto_zero.mp hy).add hν
  rw [add_zero] at ht
  apply squeeze_zero (fun _ => compact_gp_nonneg _ _) _ ht
  intro n
  have h := gp_le_ambient (X n) Y (e n) (id : Z → Z) (he n) isometry_id
  rw [Measure.map_id] at h
  exact h

theorem gp_fast_limit (X : ℕ → PolishPointedProbability)
    (hx : ∀ n, compactGP (X n).toPointedMeasured (X (n + 1)).toPointedMeasured <
      (1 / 2 : ℝ) ^ n) :
    ∃ Y : PolishPointedProbability, Tendsto
      (fun n => compactGP (X n).toPointedMeasured Y.toPointedMeasured) atTop (𝓝 0) := by
  have hm (n : ℕ) : ∃ m : MetricSpace (X n ⊕ X (n + 1)),
      CompatibleSumMetric (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m ∧
      commonAmbientGPCost (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m <
        (1 / 2 : ℝ) ^ n := by
    let C := {δ : ℝ | ∃ m : MetricSpace (X n ⊕ X (n + 1)),
      CompatibleSumMetric (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m ∧
      δ = commonAmbientGPCost (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m}
    have hC : C.Nonempty := ⟨_,Metric.metricSpaceSum,⟨Metric.isometry_inl,
      Metric.isometry_inr⟩,rfl⟩
    have hb : BddBelow C := by
      refine ⟨0,?_⟩
      rintro _ ⟨m,_,rfl⟩
      unfold commonAmbientGPCost
      exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
    obtain ⟨_,⟨m,hm,rfl⟩,h⟩ := (csInf_lt_iff hb hC).mp (hx n)
    exact ⟨m,hm,h⟩
  choose m h k using hm
  obtain ⟨Z,mZ,hZ,hZ',e,he,he'⟩ := adjacent_gluing X m h
  let _ : MetricSpace Z := mZ
  let _ : CompleteSpace Z := hZ
  let _ : SecondCountableTopology Z := hZ'
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  exact ambient_limit X e he fun n => (he' n).trans_lt (k n)

theorem range_complete : CompleteSpace (range intoGP) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun _ => by positivity) (fun u hu => ?_)
  have hrep (n : ℕ) : ∃ X : PolishPointedProbability,
      intoGP (toPointedProbabilityClass X) = (u n).val := by
    obtain ⟨x,hx⟩ := (u n).property
    obtain ⟨X,rfl⟩ := Quot.exists_rep x
    exact ⟨X,hx⟩
  choose X hX using hrep
  have hx (n : ℕ) : compactGP (X n).toPointedMeasured (X (n + 1)).toPointedMeasured <
      (1 / 2 : ℝ) ^ n := by
    have h := hu n n (n + 1) le_rfl (Nat.le_succ _)
    change dist (u n).val (u (n + 1)).val < _ at h
    rw [← hX n, ← hX (n + 1)] at h
    exact h
  obtain ⟨Y,hY⟩ := gp_fast_limit X hx
  refine ⟨⟨_,mem_range_self (toPointedProbabilityClass Y)⟩,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply hY.congr
  intro n
  change _ = dist (u n).val (intoGP (toPointedProbabilityClass Y))
  rw [← hX n]
  rfl

theorem range_polish : PolishSpace (range intoGP) := by
  let _ : CompleteSpace (range intoGP) := range_complete
  let _ : SeparableSpace (range intoGP) := range_separable.separableSpace
  infer_instance

end WP.V5.MeasuredGeometry.Sampling
