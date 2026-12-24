import Papers.WP.Proof.Geometry.PointedSamplingExtension

/-! Distributional reconstruction for arbitrary probability spaces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

attribute [local instance] probabilityClassMetric

def sampleMean (k : ℕ) (f : BoundedContinuousFunction (SampledMatrix k) ℝ) :
    PointedProbabilityClass → ℝ :=
  Quot.lift (fun X => ∫ m, f m ∂finiteSampleLaw X k) (by
    intro X Y h
    have hd : Tendsto (fun _ : ℕ => compactGP X.toPointedMeasured Y.toPointedMeasured)
        atTop (𝓝 0) := by
      rw [support_zero X Y h]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds (gp_implies_weak (fun _ => X) Y hd k f))

theorem sampleMean_continuous (k : ℕ) (f : BoundedContinuousFunction (SampledMatrix k) ℝ) :
    Continuous (sampleMean k f) := by
  apply continuous_iff_seqContinuous.mpr
  intro x y h
  have hex (z : PointedProbabilityClass) : ∃ X, toPointedProbabilityClass X = z :=
    Quot.exists_rep z
  obtain ⟨Y,rfl⟩ := hex y
  choose X hX using fun n => hex (x n)
  have he : x = fun n => toPointedProbabilityClass (X n) := (funext hX).symm
  rw [he] at h ⊢
  have ht := tendsto_iff_dist_tendsto_zero.mp h
  simp only [probability_class_metric_dist,representative_dist] at ht
  exact gp_implies_weak X Y ht k f

theorem random_test_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → PolishPointedProbability)
    (hX : AEMeasurable (fun ω => toPointedProbabilityClass (X ω)) P)
    (f : BoundedContinuousFunction PointedProbabilityClass ℝ)
    (g : ∀ n : ℕ, BoundedContinuousFunction (SampledMatrix (n+1)) ℝ)
    (hg : ∀ n b, ‖g n b‖ ≤ ‖f‖)
    (he : ∀ n (A : PolishPointedProbability) (p : ℕ → Support A),
      g n (prefixMatrix A (n+1) p) = f (empiricalClass A p n)) :
    Tendsto (fun n => ∫ ω, ∫ m, g n m ∂finiteSampleLaw (X ω) (n+1) ∂P) atTop
      (𝓝 (∫ z, f z ∂P.map (fun ω => toPointedProbabilityClass (X ω)))) := by
  rw [integral_map hX f.continuous.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact ((sampleMean_continuous _ (g n)).measurable.comp_aemeasurable hX).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro ω
    let _ : IsProbabilityMeasure (finiteSampleLaw (X ω) (n+1)) := by
      unfold finiteSampleLaw
      infer_instance
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := finiteSampleLaw (X ω) (n+1))
        (f := (g n : SampledMatrix (n+1) → ℝ)) (Eventually.of_forall (hg n)))
  · exact Eventually.of_forall (fun ω => finite_tests_tendsto f g hg he (X ω))

theorem random_reconstruction {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : Ω → PolishPointedProbability) (Y : Ω' → PolishPointedProbability)
    (hX : AEMeasurable (fun ω => toPointedProbabilityClass (X ω)) P)
    (hY : AEMeasurable (fun ω => toPointedProbabilityClass (Y ω)) Q)
    (h : ∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
      (∫ ω, ∫ m, f m ∂finiteSampleLaw (X ω) k ∂P) =
        ∫ ω, ∫ m, f m ∂finiteSampleLaw (Y ω) k ∂Q) :
    P.map (fun ω => toPointedProbabilityClass (X ω)) =
      Q.map (fun ω => toPointedProbabilityClass (Y ω)) := by
  let μ : ProbabilityMeasure PointedProbabilityClass :=
    ⟨P.map (fun ω => toPointedProbabilityClass (X ω)), by
      constructor
      rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let ν : ProbabilityMeasure PointedProbabilityClass :=
    ⟨Q.map (fun ω => toPointedProbabilityClass (Y ω)), by
      constructor
      rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f hb ⟨L,hf⟩
    let F : BoundedContinuousFunction PointedProbabilityClass ℝ :=
      ⟨⟨f,hf.continuous⟩,hb⟩
    choose g hg he using finite_tests F (L:=L) hf
    have hP := random_test_limit P X hX F g hg he
    have hQ := random_test_limit Q Y hY F g hg he
    have heq : (∫ x, f x ∂μ.toMeasure) = ∫ x, f x ∂ν.toMeasure :=
      tendsto_nhds_unique (hP.congr' (Eventually.of_forall (fun n => h _ (g n)))) hQ
    rw [← heq]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht)

end WP.V5.MeasuredGeometry.Sampling
