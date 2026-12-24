import Papers.WP.Proof.RandomGeometry.V5BCNative.RandomLengthMinimum.Length

/-! The original Source minimum on an arbitrary joint probability space
with EXACT Source marginal, allowing arbitrary dependent finite length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.RandomLengthMinimum
open WP.Probability WP.Probability.SpineClassicalProposal Common OriginalSourceFCLT PathMinimum

/-- No independence or moment condition on D; the Source marginal is exact.
Every cofinal depth sequence is allowed, including nonmonotone sequences. -/
theorem actual_source_joint_minimum_shift_law :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → Spine θ.val), Measurable X → μ.map X=S.probability →
        ∀ D : Ω → ℝ, Measurable D →
        ∀ h : ℕ → ℕ, Tendsto h atTop atTop →
        ∀ (c : ℕ → ℝ) (b : ℝ), Tendsto c atTop (𝓝 b) →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => μ)
            (fun n ω => pathInf (sourceLabelPath (h n) (X ω).val)+
              2*D ω/Real.sqrt (h n : ℝ)+c n)
            νB (fun ω => pathInf (Z ω)+b) := by
  obtain ⟨σ,hσ,hLaw⟩ := actual_source_pathInf_law
  refine ⟨σ,hσ,?_⟩
  intro θ S Ω _ μ _ X hX hmap D hD h hh c b hc ΩB _ νB _ B hB Z hZ hr
  have hm (n : ℕ) : Measurable (fun ω : Ω => pathInf (sourceLabelPath (h n) (X ω).val)) :=
    measurable_pathInf.comp ((measurable_sourceLabelPath (h n)).comp (measurable_subtype_coe.comp hX))
  have hbase : LawConverges (fun _ : ℕ => μ)
      (fun n ω => pathInf (sourceLabelPath (h n) (X ω).val)) νB (fun ω => pathInf (Z ω)) := by
    intro F
    have hs := (hLaw θ S ΩB νB B hB Z hZ hr F).comp hh
    have he (n : ℕ) : (∫ ω, F (pathInf (sourceLabelPath (h n) (X ω).val)) ∂μ)=
        ∫ ω, F (pathInf (sourceLabelPath (h n) ω.val)) ∂S.probability := by
      rw [←hmap]
      exact (integral_map hX.aemeasurable
        (F.continuous.measurable.comp (measurable_pathInf.comp
          ((measurable_sourceLabelPath (h n)).comp measurable_subtype_coe))).aestronglyMeasurable).symm
    simpa only [Function.comp_def,he] using hs
  have hbaseb := lawConverges_continuous_comp _ _ _ _ (fun x : ℝ => x+b)
    (continuous_id.add continuous_const) hbase
  have hU (n : ℕ) : Integrable (fun ω => lengthError D (h n) ω+|c n-b|) μ :=
    (integrable_lengthError μ D hD (h n)).add (integrable_const _)
  have hmean : Tendsto (fun n => ∫ ω, lengthError D (h n) ω+|c n-b| ∂μ) atTop (𝓝 0) := by
    have hl := (lengthError_mean_zero μ D hD).comp hh
    have hc' : Tendsto (fun n => |c n-b|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))).abs
    have he (n : ℕ) : (∫ ω, lengthError D (h n) ω+|c n-b| ∂μ)=
        (∫ ω, lengthError D (h n) ω ∂μ)+|c n-b| := by
      rw [integral_add (integrable_lengthError μ D hD (h n)) (integrable_const _)]
      simp
    simpa only [he,zero_add,Function.comp_def] using hl.add hc'
  exact TruncatedDistanceStability.lawConverges_of_expected_truncated_distance
    (fun _ : ℕ => μ) _ _ νB _
    (fun n => ((hm n).add_const b).aemeasurable)
    (fun n => (((hm n).add ((measurable_const.mul hD).div_const _)).add_const (c n)).aemeasurable)
    ((measurable_pathInf.comp_aemeasurable hZ).add_const b)
    _ hU (fun n ω => min_one_distance_bound _ (D ω) (c n) b _ (Real.sqrt_nonneg _))
    hmean hbaseb

end WP.V5.Brownian.BC.RandomLengthMinimum
