import Papers.WP.Proof.Geometry.MeasuredScaling.CompactBounds
import Papers.WP.Proof.Geometry.CompactBallRestriction.Convergence

/-! Transport common compact GHP estimates through a simultaneous change
of the ambient distance unit and the two finite mass units. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry

/-- The same two finite measures under common distance and mass scaling.
The estimate compares the physical distances and uses the same measurable sets. -/
private theorem levyProkhorov_le_of_common_scaling
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) (K : ℝ) (haK : a ≤ K) (hbK : (b : ℝ) ≤ K) :
    let old := levyProkhorovDist μ ν
    let _ : MetricSpace Z := positiveScaledMetric a ha
    levyProkhorovDist ((b : ℝ≥0∞) • μ) ((b : ℝ≥0∞) • ν) ≤ K * old := by
  let old := levyProkhorovDist μ ν
  let oldThicken (t : ℝ) (A : Set Z) := thickening t A
  let oldDist : Z → Z → ℝ := dist
  have hOldNonneg : 0 ≤ old := ENNReal.toReal_nonneg
  have hK : 0 < K := ha.trans_le haK
  have hOld (t : ℝ) (ht : old < t) (A : Set Z) (hA : MeasurableSet A) :
      μ A ≤ ν (oldThicken t A) + ENNReal.ofReal t ∧
        ν A ≤ μ (oldThicken t A) + ENNReal.ofReal t := by
    have hE : levyProkhorovEDist μ ν < ENNReal.ofReal t := by
      apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
      rwa [ENNReal.toReal_ofReal (hOldNonneg.trans ht.le)]
    have hL := left_measure_le_of_levyProkhorovEDist_lt hE hA
    have hR := right_measure_le_of_levyProkhorovEDist_lt hE hA
    simpa only [ENNReal.toReal_ofReal (hOldNonneg.trans ht.le)] using And.intro hL hR
  have hOldMem (t : ℝ) (A : Set Z) (z : Z) (hz : z ∈ oldThicken t A) :
      ∃ w ∈ A, oldDist z w < t := mem_thickening_iff.mp hz
  let _ : MetricSpace Z := positiveScaledMetric a ha
  change levyProkhorovDist ((b : ℝ≥0∞) • μ) ((b : ℝ≥0∞) • ν) ≤ K * old
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK.le hOldNonneg)
  apply levyProkhorovEDist_le_of_forall
  intro ε A hε hεtop hA
  have hεpos := ENNReal.toReal_pos hε.bot_lt.ne' hεtop.ne
  have hL : K * old < ε.toReal :=
    (ENNReal.ofReal_lt_ofReal_iff hεpos).mp
      (by simpa only [ENNReal.ofReal_toReal hεtop.ne] using hε)
  let t := ε.toReal / K
  have ht : old < t := (lt_div_iff₀ hK).mpr (by simpa [mul_comm] using hL)
  have htpos := hOldNonneg.trans_lt ht
  have hKt : K * t = ε.toReal := by dsimp [t]; field_simp
  have hThick : oldThicken t A ⊆ thickening ε.toReal A := by
    intro z hz
    obtain ⟨w, hw, hd⟩ := hOldMem t A z hz
    refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
    change a * oldDist z w < ε.toReal
    calc
      _ < a * t := mul_lt_mul_of_pos_left hd ha
      _ ≤ K * t := mul_le_mul_of_nonneg_right haK htpos.le
      _ = _ := hKt
  have hm : (b : ℝ≥0∞) * ENNReal.ofReal t ≤ ε := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg,
      ← ENNReal.ofReal_toReal hεtop.ne]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hbK htpos.le).trans_eq hKt
  have push (σ τ : Measure Z)
      (h : σ A ≤ τ (oldThicken t A) + ENNReal.ofReal t) :
      ((b : ℝ≥0∞) • σ) A ≤ ((b : ℝ≥0∞) • τ) (thickening ε.toReal A) + ε := by
    simp only [Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ (b : ℝ≥0∞) * (τ (oldThicken t A) + ENNReal.ofReal t) := by gcongr
      _ = (b : ℝ≥0∞) * τ (oldThicken t A) + (b : ℝ≥0∞) * ENNReal.ofReal t := mul_add _ _ _
      _ ≤ _ := add_le_add (by gcongr) hm
  exact ⟨push μ ν (hOld t ht A hA).1, push ν μ (hOld t ht A hA).2⟩

private theorem hausdorffDist_le_of_common_scaling
    {Z : Type*} [MetricSpace Z] (A B : Set Z)
    (hfin : hausdorffEDist A B ≠ ⊤) (a : ℝ) (ha : 0 < a) :
    let old := hausdorffDist A B
    let _ : MetricSpace Z := positiveScaledMetric a ha
    hausdorffDist A B ≤ a * old := by
  let old := hausdorffDist A B
  let oldDist : Z → Z → ℝ := dist
  have h₁ (t : ℝ) (ht : old < t) (x : Z) (hx : x ∈ A) :
      ∃ y ∈ B, oldDist x y < t := exists_dist_lt_of_hausdorffDist_lt hx ht hfin
  have h₂ (t : ℝ) (ht : old < t) (y : Z) (hy : y ∈ B) :
      ∃ x ∈ A, oldDist x y < t := exists_dist_lt_of_hausdorffDist_lt' hy ht hfin
  have hOld : 0 ≤ old := hausdorffDist_nonneg
  let _ : MetricSpace Z := positiveScaledMetric a ha
  change hausdorffDist A B ≤ a * old
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := old + ε / a
  have ht : old < t := lt_add_of_pos_right _ (div_pos hε ha)
  have hat : a * t = a * old + ε := by dsimp [t]; field_simp
  apply hausdorffDist_le_of_mem_dist (add_nonneg (mul_nonneg ha.le hOld) hε.le)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h₁ t ht x hx
    refine ⟨y, hy, ?_⟩
    change a * oldDist x y ≤ _
    exact ((mul_lt_mul_of_pos_left hxy ha).trans_eq hat).le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h₂ t ht y hy
    refine ⟨x, hx, ?_⟩
    rw [dist_comm]
    change a * oldDist x y ≤ _
    exact ((mul_lt_mul_of_pos_left hxy ha).trans_eq hat).le

private theorem common_ambient_cost_le_of_common_scaling
    (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) (K : ℝ) (haK : a ≤ K) (hbK : (b : ℝ) ≤ K) :
    let U := scaleCompact X a ha b
    let V := scaleCompact Y a ha b
    ∃ m' : MetricSpace (U ⊕ V), CompatibleSumMetric U.toPointedMeasured V.toPointedMeasured m' ∧
      commonAmbientGHPCost U.toPointedMeasured V.toPointedMeasured m' ≤
        K * commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m := by
  intro U V
  let sumTop : TopologicalSpace (X ⊕ Y) := @instTopologicalSpaceSum X Y inferInstance inferInstance
  let bor : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) sumTop
  let _ : MeasurableSpace (X ⊕ Y) := bor
  let l : X → X ⊕ Y := Sum.inl
  let r : Y → X ⊕ Y := Sum.inr
  have hMl : Measurable l := by
    let _ : TopologicalSpace (X ⊕ Y) := sumTop
    let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    exact continuous_inl.measurable
  have hMr : Measurable r := by
    let _ : TopologicalSpace (X ⊕ Y) := sumTop
    let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    exact continuous_inr.measurable
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hl : Isometry l := hm.1
  have hr : Isometry r := hm.2
  let μ := X.measure.map l
  let ν := Y.measure.map r
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hHfinite : hausdorffEDist (range l) (range r) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨l X.root, mem_range_self _⟩ ⟨r Y.root, mem_range_self _⟩
      (isCompact_range hl.continuous).isBounded (isCompact_range hr.continuous).isBounded
  have hH := hausdorffDist_le_of_common_scaling (range l) (range r) hHfinite a ha
  have hLP := levyProkhorov_le_of_common_scaling μ ν a ha b K haK hbK
  let root := dist (l X.root) (r Y.root)
  let H := hausdorffDist (range l) (range r)
  let LP := levyProkhorovDist μ ν
  have hh : 0 ≤ H := hausdorffDist_nonneg
  have hroot : 0 ≤ root := dist_nonneg
  let m' : MetricSpace (U ⊕ V) := @positiveScaledMetric (X ⊕ Y) m a ha
  refine ⟨m', ?_, ?_⟩
  · let _ : MetricSpace (U ⊕ V) := m'
    constructor
    · apply @Isometry.of_dist_eq U (U ⊕ V) U.metric.toPseudoMetricSpace
        m'.toPseudoMetricSpace Sum.inl
      intro x y
      change a * @dist (X ⊕ Y) m.toDist (l x) (l y) = a * @dist X X.metric.toDist x y
      rw [hl.dist_eq]
    · apply @Isometry.of_dist_eq V (U ⊕ V) V.metric.toPseudoMetricSpace
        m'.toPseudoMetricSpace Sum.inr
      intro x y
      change a * @dist (X ⊕ Y) m.toDist (r x) (r y) = a * @dist Y Y.metric.toDist x y
      rw [hr.dist_eq]
  have hU : @Measure.map U (U ⊕ V) U.measurable bor Sum.inl U.measure =
      (b : ℝ≥0∞) • μ := by
    exact Measure.map_smul _ hMl.aemeasurable
  have hV : @Measure.map V (U ⊕ V) V.measurable bor Sum.inr V.measure =
      (b : ℝ≥0∞) • ν := by
    exact Measure.map_smul _ hMr.aemeasurable
  let _ : MetricSpace (U ⊕ V) := m'
  let _ : TopologicalSpace (U ⊕ V) := m'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (U ⊕ V) := bor
  unfold commonAmbientGHPCost
  rw [hU, hV]
  calc
    _ ≤ a * root + a * H + K * LP := add_le_add (add_le_add_right hH _) hLP
    _ ≤ K * root + K * H + K * LP := by gcongr
    _ = _ := by ring

/-- Uniform Lipschitz comparison under the same positive distance scaling
and finite mass scaling for any pair of actual compact rooted carriers. -/
theorem compact_ghp_common_scaling_le (X Y : CompactPointedMeasured)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    compactGHP (scaleCompact X a ha b).toPointedMeasured (scaleCompact Y a ha b).toPointedMeasured ≤
      max a (b : ℝ) * compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  let K := max a (b : ℝ)
  have hK : 0 < K := ha.trans_le (le_max_left _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : compactGHP X.toPointedMeasured Y.toPointedMeasured <
      compactGHP X.toPointedMeasured Y.toPointedMeasured + ε / K :=
    lt_add_of_pos_right _ (div_pos hε hK)
  obtain ⟨v, ⟨m, hm, rfl⟩, hv⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp hs
  obtain ⟨m', hm', hCost⟩ := common_ambient_cost_le_of_common_scaling X Y m hm a ha b K
    (le_max_left _ _) (le_max_right _ _)
  have hInf : compactGHP (scaleCompact X a ha b).toPointedMeasured
      (scaleCompact Y a ha b).toPointedMeasured ≤
      commonAmbientGHPCost (scaleCompact X a ha b).toPointedMeasured
        (scaleCompact Y a ha b).toPointedMeasured m' :=
    csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow (scaleCompact X a ha b)
      (scaleCompact Y a ha b)) ⟨m', hm', rfl⟩
  refine hInf.trans (hCost.trans ?_)
  calc
    _ ≤ K * (compactGHP X.toPointedMeasured Y.toPointedMeasured + ε / K) :=
      mul_le_mul_of_nonneg_left hv.le hK.le
    _ = _ := by field_simp; dsimp [K]; ring

private theorem scale_compact_rooted_isometry (X Y : CompactPointedMeasured)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0)
    (h : RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) :
    RootedMeasuredIsometry (scaleCompact X a ha b).toPointedMeasured
      (scaleCompact Y a ha b).toPointedMeasured := by
  obtain ⟨e, hroot, hμ⟩ := h
  let U := (scaleCompact X a ha b).toPointedMeasured
  let V := (scaleCompact Y a ha b).toPointedMeasured
  have he : @Isometry U V U.metric.toEMetricSpace.toPseudoEMetricSpace
      V.metric.toEMetricSpace.toPseudoEMetricSpace (fun x => e x) := by
    apply @Isometry.of_dist_eq U V U.metric.toPseudoMetricSpace V.metric.toPseudoMetricSpace
    intro x y
    change a * @dist Y Y.metric.toDist (e x) (e y) = a * @dist X X.metric.toDist x y
    rw [e.isometry.dist_eq]
  refine ⟨⟨e.toEquiv, he⟩, hroot, ?_⟩
  change Measure.map e ((b : ℝ≥0∞) • X.measure) = (b : ℝ≥0∞) • Y.measure
  rw [Measure.map_smul _ e.isometry.continuous.measurable.aemeasurable, hμ]

/-- Rescale a compact rooted measured isometry class using its actual
metric and measure units. The construction descends to the same quotient. -/
def compactGHPRescale (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : CompactGHP → CompactGHP :=
  Quot.lift (fun X => toCompactGHP (scaleCompact X a ha b))
    (fun X Y h => Quot.sound (scale_compact_rooted_isometry X Y a ha b h))

theorem compact_ghp_rescale_lipschitz (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    LipschitzWith (max a.toNNReal b) (compactGHPRescale a ha b) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine Quot.inductionOn x ?_
  intro X
  refine Quot.inductionOn y ?_
  intro Y
  have eq (A B : CompactPointedMeasured) : dist (toCompactGHP A) (toCompactGHP B) =
      compactGHP A.toPointedMeasured B.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq A B
  change dist (toCompactGHP (scaleCompact X a ha b)) (toCompactGHP (scaleCompact Y a ha b)) ≤
    (max a.toNNReal b : ℝ≥0) * dist (toCompactGHP X) (toCompactGHP Y)
  rw [eq, eq, NNReal.coe_max, Real.coe_toNNReal _ ha.le]
  exact compact_ghp_common_scaling_le X Y a ha b


/-- Joint convergence in the compact rooted carrier and in the two units. -/
theorem compact_ghp_rescale_tendsto {ι : Type*} (F : Filter ι)
    (X : ι → CompactGHP) (Y : CompactGHP)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (b : ι → ℝ≥0)
    (d : ℝ) (hd : 0 < d) (c : ℝ≥0)
    (hA : Tendsto a F (𝓝 d)) (hB : Tendsto b F (𝓝 c)) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    Tendsto X F (𝓝 Y) →
      Tendsto (fun i => compactGHPRescale (a i) (ha i) (b i) (X i)) F
        (𝓝 (compactGHPRescale d hd c Y)) := by
  dsimp only
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  intro hX
  have hY : Tendsto (fun i => compactGHPRescale (a i) (ha i) (b i) Y) F
      (𝓝 (compactGHPRescale d hd c Y)) := by
    refine Quot.inductionOn Y ?_
    intro Z
    exact compact_ghp_rescaling_tendsto F Z a ha b d hd c hA hB
  have hb' : Tendsto (fun i => (b i : ℝ)) F (𝓝 (c : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hB
  have hmax : Tendsto (fun i => max (a i) (b i : ℝ)) F (𝓝 (max d (c : ℝ))) :=
    hA.max hb'
  have hUpper := (hmax.mul (tendsto_iff_dist_tendsto_zero.mp hX)).add
    (tendsto_iff_dist_tendsto_zero.mp hY)
  simp only [mul_zero, zero_add] at hUpper
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => dist_nonneg) fun i => ?_
  let Yᵢ := compactGHPRescale (a i) (ha i) (b i) Y
  have hNear : dist (compactGHPRescale (a i) (ha i) (b i) (X i)) Yᵢ ≤
      max (a i) (b i : ℝ) * dist (X i) Y := by
    have h := (compact_ghp_rescale_lipschitz (a i) (ha i) (b i)).dist_le_mul (X i) Y
    simpa only [Yᵢ, NNReal.coe_max, Real.coe_toNNReal _ (ha i).le] using h
  exact (dist_triangle _ Yᵢ _).trans (add_le_add hNear le_rfl)

end WP.V5.MeasuredGeometry
