import Papers.WP.Proof.Geometry.Sampling.Matrix

/-! Weak convergence of marked samples in the original GP topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

theorem compatible_complete_sum_topology (X Y : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X Y m) :
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSum : TopologicalSpace (X ⊕ Y)) := by
  let _ : MetricSpace (X ⊕ Y) := m
  let T := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : TopologicalSpace (X ⊕ Y) := T
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  apply TopologicalSpace.ext_iff.mpr
  intro S
  constructor
  · intro hS
    exact isOpen_sum_iff.mpr ⟨hS.preimage hL.continuous,hS.preimage hR.continuous⟩
  · intro hS
    obtain ⟨hLeft,hRight⟩ := isOpen_sum_iff.mp hS
    have hCover : Sᶜ = (Sum.inl : X → X ⊕ Y) '' ((Sum.inl : X → X ⊕ Y) ⁻¹' Sᶜ) ∪
        (Sum.inr : Y → X ⊕ Y) '' ((Sum.inr : Y → X ⊕ Y) ⁻¹' Sᶜ) := by
      ext x
      cases x <;> simp
    apply isClosed_compl_iff.mp
    rw [hCover]
    exact (hL.isClosedEmbedding.isClosedMap _ hLeft.isClosed_compl).union
      (hR.isClosedEmbedding.isClosedMap _ hRight.isClosed_compl)

theorem sampled_bound (X Y : PolishPointedProbability) (k : ℕ) {r : ℝ}
    (hc : compactGP X.toPointedMeasured Y.toPointedMeasured < r) :
    levyProkhorovDist (finiteSampleLaw X k) (finiteSampleLaw Y k) ≤
      2 * (((k : ℝ) + 1) * r) := by
  let C := {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
    CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
      δ = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m}
  have hC : C.Nonempty :=
    ⟨_, Metric.metricSpaceSum, ⟨Metric.isometry_inl, Metric.isometry_inr⟩, rfl⟩
  have hb : BddBelow C := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, _, rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := (csInf_lt_iff hb hC).mp hc
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel _ instTopologicalSpaceSum
  have : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun t => @borel (X ⊕ Y) t)
      (compatible_complete_sum_topology X.toPointedMeasured Y.toPointedMeasured m hm).symm⟩
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hr : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  have : TopologicalSpace.SeparableSpace (X ⊕ Y) := by
    apply TopologicalSpace.isSeparable_univ_iff.mp
    rw [← Set.range_inl_union_range_inr]
    exact (TopologicalSpace.isSeparable_range hl.continuous).union
      (TopologicalSpace.isSeparable_range hr.continuous)
  have : SecondCountableTopology (X ⊕ Y) := inferInstance
  rw [matrix_law X k _ hl, matrix_law Y k _ hr]
  let μ := X.measure.map (Sum.inl : X → X ⊕ Y)
  let ν := Y.measure.map (Sum.inr : Y → X ⊕ Y)
  change dist (Sum.inl X.root) (Sum.inr Y.root) + levyProkhorovDist μ ν < r at h
  have hnn : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  exact matrix_bound μ ν (Sum.inl X.root) (Sum.inr Y.root)
    ((le_add_of_nonneg_right hnn).trans_lt h)
    ((le_add_of_nonneg_left dist_nonneg).trans_lt h) k

theorem gp_implies_weak (Xn : ℕ → PolishPointedProbability) (X : PolishPointedProbability)
    (h : Tendsto (fun n => compactGP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0)) (k : ℕ) (f : BoundedContinuousFunction (SampledMatrix k) ℝ) :
    Tendsto (fun n => ∫ m, f m ∂finiteSampleLaw (Xn n) k)
      atTop (𝓝 (∫ m, f m ∂finiteSampleLaw X k)) := by
  let D (Y : PolishPointedProbability) : LevyProkhorov (ProbabilityMeasure (SampledMatrix k)) :=
    .ofMeasure ⟨finiteSampleLaw Y k, by unfold finiteSampleLaw; infer_instance⟩
  have hd : Tendsto (fun n => D (Xn n)) atTop (𝓝 (D X)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let r := ε / (4 * ((k : ℝ) + 1))
    have hr : 0 < r := by unfold r; positivity
    filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    refine (sampled_bound (Xn n) X k hn).trans_lt ?_
    have hh : 4 * ((k : ℝ) + 1) * r = ε := by
      unfold r
      exact mul_div_cancel₀ _ (by positivity)
    linarith only [he, hh]
  have hw := (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto (D X)).comp hd
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f

end WP.V5.MeasuredGeometry.Sampling
