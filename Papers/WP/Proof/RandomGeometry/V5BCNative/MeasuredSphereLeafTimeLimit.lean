import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereLeafTimeKernel
import Papers.WP.Proof.Probability.V5ConditionalProbabilityTransportStatements

/-! Rounded time in the same full-area sample is within the finite leaf mesh
of the original contour time. This yields the weak conditional law change
in (Y.13) without resampling the physical root. -/

noncomputable section
set_option autoImplicit false
open Metric Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian
open WP.V5.Local.Representation
open WP.V5.Brownian.Classical WP.V5.Brownian.Classical.ConditionalTransport

/-- The original contour-time law before selecting its nearest leaf. -/
def fullAreaContourTimeKernel {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ) (contourTime : Ω × ℍ → I) :
    Kernel Ω I :=
  ((Kernel.id : Kernel Ω Ω) ⊗ₖ (fullAreaUpstairsKernel.comap (fun p : Ω × Ω => Γ p.1)
    (hΓ.comp measurable_fst))).map contourTime

theorem fullAreaContourTimeKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω) :
    fullAreaContourTimeKernel Γ hΓ contourTime ω =
      (fullAreaUpstairsKernel (Γ ω)).map (fun z => contourTime (ω,z)) := by
  have hωf : Measurable (fun z : ℍ => contourTime (ω,z)) :=
    hContour.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [fullAreaContourTimeKernel, Kernel.map_apply' _ hContour _ hs,
    Kernel.compProd_apply (hContour hs), Kernel.id_apply,
    lintegral_dirac' ω (Kernel.measurable_kernel_prodMk_left' (hContour hs) ω),
    Kernel.comap_apply _ (g := fun p : Ω × Ω => Γ p.1) (hΓ.comp measurable_fst),
    Measure.map_apply hωf hs]
  rfl

theorem fullAreaContourTimeKernel_isMarkov {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    IsMarkovKernel (fullAreaContourTimeKernel Γ hΓ contourTime) := by
  constructor
  intro ω
  rw [fullAreaContourTimeKernel_apply Γ hΓ contourTime hContour]
  have hωf : Measurable (fun z : ℍ => contourTime (ω,z)) :=
    hContour.comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hωf.aemeasurable).mpr inferInstance

private theorem levyProkhorovDist_readout_le {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ a, |f a - g a| ≤ r) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ r := by
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  apply levyProkhorovDist_le_of_forall_le _ _ hr
  intro t s ht hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg isOpen_thickening.measurableSet]
  have hSub : f ⁻¹' s ⊆ g ⁻¹' thickening t s := by
    intro a ha
    refine mem_thickening_iff.mpr ⟨f a, ha, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (h a).trans_lt ht
  exact (measure_mono hSub).trans (le_add_of_nonneg_right bot_le)

/-- If the leaf visit times are a mesh of radius r in the original contour,
the nearest rounded and unrounded time laws of the physical area sample
are at most r apart in the actual weak probability metric. -/
theorem fullAreaLeafTimeKernel_levyProkhorov_le_mesh {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω)
    {r : ℝ} (hr : 0 ≤ r)
    (hMesh : ∀ s : I, ∃ i, |(s : ℝ) - times ω i| ≤ r) :
    let _ := fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes contourTime hContour
    let _ := fullAreaContourTimeKernel_isMarkov Γ hΓ contourTime hContour
    levyProkhorovDist
      (realLaw (fullAreaLeafTimeKernel Γ hΓ times contourTime).fst ω).toMeasure
      (realLaw (fullAreaContourTimeKernel Γ hΓ contourTime) ω).toMeasure ≤ r := by
  intro hRounded hOriginal
  let := hRounded
  let := hOriginal
  have hTime : Measurable (fun z : ℍ => contourTime (ω,z)) :=
    hContour.comp (measurable_const.prodMk measurable_id)
  have hRound := measurable_nearestLeafTime (fun _ : ℍ => times ω)
    (fun z => contourTime (ω,z)) (fun _ => measurable_const) hTime
  simp only [realLaw, ProbabilityMeasure.toMeasure_map]
  change levyProkhorovDist
    (((fullAreaLeafTimeKernel Γ hΓ times contourTime).fst ω).map ((↑) : I → ℝ))
    (((fullAreaContourTimeKernel Γ hΓ contourTime) ω).map ((↑) : I → ℝ)) ≤ r
  rw [(fullAreaLeafTimeKernel_marginals Γ hΓ times hTimes contourTime hContour ω).2,
    fullAreaContourTimeKernel_apply Γ hΓ contourTime hContour ω,
    Measure.map_map measurable_subtype_coe hRound,
    Measure.map_map measurable_subtype_coe hTime]
  apply levyProkhorovDist_readout_le _ (measurable_subtype_coe.comp hRound)
    (measurable_subtype_coe.comp hTime) hr
  intro z
  obtain ⟨i, hi⟩ := hMesh (contourTime (ω,z))
  change |(nearestLeafTime (times ω) (contourTime (ω,z)) : ℝ) - contourTime (ω,z)| ≤ r
  rw [abs_sub_comm]
  exact (nearestLeafIndex_min (times ω) (contourTime (ω,z)) i).trans hi

/-- Conditional weak convergence of the unrounded original time to uniform
carries over to its nearest leaf time as the actual contour mesh tends to zero
in probability. The law in the conclusion is the time marginal of the
very same full-area root kernel. -/
theorem fullAreaLeafTimeKernel_weak_of_contour_and_mesh_along_sizes {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ)
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (times : ∀ n, Ω n → Fin (size n + 1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (mesh : ∀ n, Ω n → ℝ) (hNonnegative : ∀ n ω, 0 ≤ mesh n ω)
    (hMesh : ∀ n ω (s : I), ∃ i, |(s : ℝ) - times n ω i| ≤ mesh n ω)
    (hGap : ∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ mesh n ω}) atTop (𝓝 0)) :
    let raw n := fullAreaContourTimeKernel (Γ n) (hΓ n) (contourTime n)
    let round n := (fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)).fst
    let _ : ∀ n, IsMarkovKernel (raw n) :=
      fun n => fullAreaContourTimeKernel_isMarkov (Γ n) (hΓ n) (contourTime n) (hContour n)
    let _ : ∀ n, IsMarkovKernel (round n) := fun n => by
      let := fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n)
        (contourTime n) (hContour n)
      infer_instance
    WeakInProbabilityToUniform P raw → WeakInProbabilityToUniform P round := by
  intro raw round hRaw hRound hWeak
  let := hRaw
  let := hRound
  rw [weak_probability_iff_levyProkhorov] at hWeak ⊢
  intro ε hε
  have hHalf := half_pos hε
  have hTop := (hGap (ε/2) hHalf).add (hWeak (ε/2) hHalf)
  rw [zero_add] at hTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
    (fun _ => bot_le) ?_
  intro n
  refine (measure_mono (t := {ω | ε/2 ≤ mesh n ω} ∪
    {ω | ε/2 ≤ levyProkhorovDist (realLaw (raw n) ω).toMeasure uniformUnitInterval.toMeasure}) ?_).trans
      (measure_union_le _ _)
  intro ω hω
  by_contra hn
  have hBound := fullAreaLeafTimeKernel_levyProkhorov_le_mesh (Γ n) (hΓ n) (times n)
    (hTimes n) (contourTime n) (hContour n) ω (hNonnegative n ω) (hMesh n ω)
  have hTri := levyProkhorovDist_triangle (realLaw (round n) ω).toMeasure
    (realLaw (raw n) ω).toMeasure uniformUnitInterval.toMeasure
  change ε ≤ levyProkhorovDist (realLaw (round n) ω).toMeasure uniformUnitInterval.toMeasure at hω
  change ¬ (ε/2 ≤ mesh n ω ∨ ε/2 ≤
    levyProkhorovDist (realLaw (raw n) ω).toMeasure uniformUnitInterval.toMeasure) at hn
  have h₁ := lt_of_not_ge (fun h => hn (Or.inl h))
  have h₂ := lt_of_not_ge (fun h => hn (Or.inr h))
  change levyProkhorovDist (realLaw (round n) ω).toMeasure
    (realLaw (raw n) ω).toMeasure ≤ mesh n ω at hBound
  linarith only [hω, hTri, hBound, h₁, h₂]

/-- The original natural-size specialization. -/
theorem fullAreaLeafTimeKernel_weak_of_contour_and_mesh {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (times : ∀ n, Ω n → Fin (n + 1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (mesh : ∀ n, Ω n → ℝ) (hNonnegative : ∀ n ω, 0 ≤ mesh n ω)
    (hMesh : ∀ n ω (s : I), ∃ i, |(s : ℝ) - times n ω i| ≤ mesh n ω)
    (hGap : ∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ mesh n ω}) atTop (𝓝 0)) :
    let raw n := fullAreaContourTimeKernel (Γ n) (hΓ n) (contourTime n)
    let round n := (fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)).fst
    let _ : ∀ n, IsMarkovKernel (raw n) :=
      fun n => fullAreaContourTimeKernel_isMarkov (Γ n) (hΓ n) (contourTime n) (hContour n)
    let _ : ∀ n, IsMarkovKernel (round n) := fun n => by
      let := fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n)
        (contourTime n) (hContour n)
      infer_instance
    WeakInProbabilityToUniform P raw → WeakInProbabilityToUniform P round := by
  exact fullAreaLeafTimeKernel_weak_of_contour_and_mesh_along_sizes P id Γ hΓ times hTimes contourTime hContour mesh hNonnegative hMesh hGap


end WP.V5.Brownian
