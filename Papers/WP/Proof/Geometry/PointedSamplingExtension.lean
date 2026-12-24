import Papers.WP.Proof.Geometry.PointedSamplingDistance

/-! Uniformly bounded tests of the actual finite sample matrices. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

attribute [local instance] probabilityClassMetric

private theorem extend_bounded {A B : Type*} [MetricSpace B] (φ : A → B) (f : A → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) {L : ℝ≥0}
    (h : ∀ x y, dist (f x) (f y) ≤ L * dist (φ x) (φ y)) :
    ∃ g : BoundedContinuousFunction B ℝ, (∀ b, ‖g b‖ ≤ M) ∧ ∀ x, g (φ x) = f x := by
  have hfactor : f.FactorsThrough φ := by
    intro x y he
    have h' := h x y
    rw [he,dist_self,mul_zero] at h'
    exact dist_eq_zero.mp (le_antisymm h' dist_nonneg)
  let F := Function.extend φ f (fun _ => 0)
  have he : ∀ x, F (φ x) = f x := hfactor.extend_apply _
  have hl : LipschitzOnWith L F (range φ) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [he,he]
    exact h x y
  obtain ⟨G,hG,hEq⟩ := hl.extend_real
  let H : C(B,ℝ) := ⟨fun b => max (-M) (min M (G b)),
    continuous_const.max (continuous_const.min hG.continuous)⟩
  have hH (b : B) : ‖H b‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.mkOfBound H (M+M) ?_,hH,?_⟩
  · intro x y
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hH x) (hH y))
  · intro x
    change max (-M) (min M (G (φ x))) = f x
    have hx := hf x
    rw [Real.norm_eq_abs,abs_le] at hx
    rw [← hEq (show φ x ∈ range φ from ⟨x,rfl⟩),he,min_eq_right hx.2,max_eq_right hx.1]

theorem finite_tests (f : BoundedContinuousFunction PointedProbabilityClass ℝ)
    {L : ℝ≥0} (hf : LipschitzWith L f) (n : ℕ) :
    ∃ g : BoundedContinuousFunction (SampledMatrix (n+1)) ℝ,
      (∀ b, ‖g b‖ ≤ ‖f‖) ∧ ∀ (X : PolishPointedProbability) (p : ℕ → Support X),
        g (prefixMatrix X (n+1) p) = f (empiricalClass X p n) := by
  let A := Σ X : PolishPointedProbability, ℕ → Support X
  let φ : A → SampledMatrix (n+1) := fun u => prefixMatrix u.1 (n+1) u.2
  let h : A → ℝ := fun u => f (empiricalClass u.1 u.2 n)
  have hc (x y : A) : dist (h x) (h y) ≤ L * dist (φ x) (φ y) :=
    (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (empirical_class_dist x.1 y.1 x.2 y.2 n) L.coe_nonneg)
  obtain ⟨g,hg,he⟩ := extend_bounded φ h ‖f‖ (norm_nonneg _) (fun _ => f.norm_coe_le_norm _) hc
  exact ⟨g,hg,fun X p => he ⟨X,p⟩⟩

theorem finite_tests_tendsto (f : BoundedContinuousFunction PointedProbabilityClass ℝ)
    (g : ∀ n : ℕ, BoundedContinuousFunction (SampledMatrix (n+1)) ℝ)
    (hg : ∀ n b, ‖g n b‖ ≤ ‖f‖)
    (he : ∀ n (X : PolishPointedProbability) (p : ℕ → Support X),
      g n (prefixMatrix X (n+1) p) = f (empiricalClass X p n))
    (X : PolishPointedProbability) :
    Tendsto (fun n => ∫ m, g n m ∂finiteSampleLaw X (n+1))
      atTop (𝓝 (f (toPointedProbabilityClass X))) := by
  have hcon (n : ℕ) : Continuous (fun p => g n (prefixMatrix X (n+1) p)) :=
    (g n).continuous.comp (prefixMatrix_continuous _ _)
  have ht : Tendsto (fun n => ∫ p, g n (prefixMatrix X (n+1) p) ∂supportSequences X) atTop
      (𝓝 (∫ _ : ℕ → Support X, f (toPointedProbabilityClass X) ∂supportSequences X)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (hcon n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun _ => hg n _
    · filter_upwards [supportSamples_good X] with p hp
      simp only [he]
      exact (f.continuous.tendsto _).comp (empirical_class_limit X p hp)
  rw [integral_const, probReal_univ, one_smul] at ht
  apply ht.congr'
  filter_upwards with n
  rw [← prefixMatrix_law,integral_map (prefixMatrix_continuous X _).measurable.aemeasurable
    (g n).continuous.aestronglyMeasurable]

end WP.V5.MeasuredGeometry.Sampling
