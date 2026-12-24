import Papers.WP.Proof.Local.FullWindowProjective.TVPushforward

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport WP.V5.Local.Factorial.TVProof
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

theorem event_tv_symm (μ ν : Measure E) : totalVariationDistance μ ν=totalVariationDistance ν μ := by
  unfold totalVariationDistance
  apply congrArg sSup
  apply congrArg Set.range
  funext B
  exact abs_sub_comm _ _

theorem event_tv_triangle (μ η ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure η] [IsFiniteMeasure ν] :
    totalVariationDistance μ ν ≤ totalVariationDistance μ η+totalVariationDistance η ν := by
  apply totalVariationDistance_le
  intro s hs
  exact (abs_sub_le (μ s).toReal (η s).toReal (ν s).toReal).trans
    (add_le_add (event_le_totalVariationDistance μ η s hs) (event_le_totalVariationDistance η ν s hs))

theorem event_tv_eq_zero_iff (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalVariationDistance μ ν=0 ↔ μ=ν := by
  constructor
  · intro h
    apply Measure.ext
    intro s hs
    have he := event_le_totalVariationDistance μ ν s hs
    rw [h] at he
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp
      (sub_eq_zero.mp (abs_nonpos_iff.mp he))
  · rintro rfl
    apply le_antisymm _ (totalVariationDistance_nonneg μ μ)
    exact totalVariationDistance_le μ μ 0 (fun _ _ => by simp)

theorem event_tv_limit_map (μ : ℕ → Measure E) (ν : Measure E)
    [∀ k, IsFiniteMeasure (μ k)] [IsFiniteMeasure ν] (f : E → F) (hf : Measurable f)
    (hμ : Tendsto (fun k => totalVariationDistance (μ k) ν) atTop (𝓝 0)) :
    Tendsto (fun k => totalVariationDistance ((μ k).map f) (ν.map f)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => event_tv_map_le (μ k) ν f hf) hμ

theorem event_tv_limit_unique (μ : ℕ → Measure E) (ν η : Measure E)
    [∀ k, IsFiniteMeasure (μ k)] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hν : Tendsto (fun k => totalVariationDistance (μ k) ν) atTop (𝓝 0))
    (hη : Tendsto (fun k => totalVariationDistance (μ k) η) atTop (𝓝 0)) : ν=η := by
  have he : totalVariationDistance ν η ≤ 0 := by
    have ht : Tendsto (fun k => totalVariationDistance (μ k) ν +
        totalVariationDistance (μ k) η) atTop (𝓝 0) := by simpa only [zero_add] using hν.add hη
    exact ge_of_tendsto' ht fun k => by
      simpa only [event_tv_symm (μ k) ν] using event_tv_triangle ν (μ k) η
  exact (event_tv_eq_zero_iff ν η).mp
    (le_antisymm he (totalVariationDistance_nonneg ν η))

/-- The actual prelimit restriction identity and TV convergence force the
limiting FULL-window laws to be consistent; no compatibility field is added. -/
theorem full_window_limit_consistency (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (ν : ℕ → Measure (Configuration PSL2))
    [∀ n, IsFiniteMeasure (ν n)]
    (hν : ∀ n : ℕ, Tendsto
      (fun k => totalVariationDistance ((ρ k).map (fun Γ => actualFullWindow Γ n)) (ν n)) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m) :
    (ν m).map (restrictConfiguration (window (n : ℝ)))=ν n := by
  have he (k : ℕ) : ((ρ k).map (fun Γ => actualFullWindow Γ m)).map
      (restrictConfiguration (window (n : ℝ)))=(ρ k).map (fun Γ => actualFullWindow Γ n) := by
    rw [Measure.map_map (measurable_restrictConfiguration _ (measurable_integer_window n))
      (measurable_actual_full_window m)]
    congr 1
    funext Γ
    exact (smaller_window_eq_restriction (actualWindows Γ) hnm).symm
  have hm := event_tv_limit_map (fun k => (ρ k).map (fun Γ => actualFullWindow Γ m)) (ν m)
    (restrictConfiguration (window (n : ℝ)))
    (measurable_restrictConfiguration _ (measurable_integer_window n)) (hν m)
  simp only [he] at hm
  exact event_tv_limit_unique (fun k => (ρ k).map (fun Γ => actualFullWindow Γ n))
    _ _ hm (hν n)

/-- Uniform event-TV convergence transfers an actual measurable support event.
This uses no weak-closedness or standard-Borel assertion about the locus. -/
theorem ae_support_of_event_tv_limit (μ : ℕ → Measure E) (ν : Measure E)
    [∀ k, IsFiniteMeasure (μ k)] [IsFiniteMeasure ν] (s : Set E) (hs : MeasurableSet s)
    (hμ : ∀ k, ∀ᵐ a ∂μ k, a ∈ s)
    (hTV : Tendsto (fun k => totalVariationDistance (μ k) ν) atTop (𝓝 0)) :
    ∀ᵐ a ∂ν, a ∈ s := by
  have hz (k : ℕ) : μ k sᶜ=0 := by
    have h := hμ k
    rw [ae_iff] at h
    exact h
  have hb (k : ℕ) : (ν sᶜ).toReal ≤ totalVariationDistance (μ k) ν := by
    have h := event_le_totalVariationDistance (μ k) ν sᶜ hs.compl
    simpa only [hz k,ENNReal.toReal_zero,zero_sub,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg] using h
  have he : (ν sᶜ).toReal=0 := le_antisymm (ge_of_tendsto' hTV hb) ENNReal.toReal_nonneg
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top ν sᶜ)).mp he

theorem full_window_limit_realizable (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (ν : Measure (Configuration PSL2)) [IsFiniteMeasure ν]
    (N : ℕ) (hν : Tendsto
      (fun k => totalVariationDistance ((ρ k).map (fun Γ => actualFullWindow Γ N)) ν) atTop (𝓝 0)) :
    ∀ᵐ q ∂ν, RealizableAt N q := by
  apply ae_support_of_event_tv_limit (fun k => (ρ k).map (fun Γ => actualFullWindow Γ N)) ν
    {q | RealizableAt N q} (measurableSet_realizableAt N) _ hν
  intro k
  apply (ae_map_iff (measurable_actual_full_window N).aemeasurable (measurableSet_realizableAt N)).mpr
  exact ae_of_all _ fun Γ => actual_full_window_realizable Γ N

/-- Any genuine projective product extension of actual full-window TV limits
is supported on real groups, with every original limiting window marginal.
The product extension and statistical TV estimates are explicit hypotheses. -/
theorem actual_group_law_of_tv_limit_extension (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (ν : ℕ → Measure (Configuration PSL2))
    (hprob : ∀ n, IsProbabilityMeasure (ν n))
    (hν : ∀ n, Tendsto
      (fun k => totalVariationDistance ((ρ k).map (fun Γ => actualFullWindow Γ n)) (ν n)) atTop (𝓝 0))
    (μ : Measure WindowSequence)
    (hμ : IsProjectiveLimit (α := fun _ : ℕ => Configuration PSL2) μ (directedJointLaw ν)) :
    IsProbabilityMeasure (decodedGroupMeasure μ) ∧
      ∀ n, (decodedGroupMeasure μ).map (fun Γ => actualFullWindow Γ n)=ν n := by
  let (n : ℕ) : IsProbabilityMeasure (ν n) := hprob n
  exact actual_group_law_of_product_extension ν hprob
    (fun n => full_window_limit_realizable ρ (ν n) n (hν n)) μ hμ

end WP.V5.Local.WindowProjective
