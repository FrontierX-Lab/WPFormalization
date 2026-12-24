import Papers.WP.Proof.Geometry.CompactGHPMetric.ZeroMeasure
import Mathlib.Topology.MetricSpace.Gluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.MeasuredGeometry

theorem levyProkhorovDist_le_of_same_measure_pairing
    {U V : Type*} [MeasurableSpace U] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure U) (f g : U → V) (hf : Measurable f) (hg : Measurable g)
    (δ : ℝ) (hδ : 0 ≤ δ) (hPair : ∀ u, dist (f u) (g u) ≤ δ) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ δ := by
  apply ENNReal.toReal_le_of_le_ofReal hδ
  apply levyProkhorovEDist_le_of_forall
  intro ε S hε hεt hS
  have hDist : δ < ε.toReal := by
    apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.bot_lt.ne' hεt.ne)).mp
    rwa [ENNReal.ofReal_toReal hεt.ne]
  rw [Measure.map_apply hf hS, Measure.map_apply hg hS,
    Measure.map_apply hf isOpen_thickening.measurableSet, Measure.map_apply hg isOpen_thickening.measurableSet]
  constructor <;> apply le_add_right <;> apply measure_mono
  · intro u hu
    exact mem_thickening_iff.mpr ⟨f u,hu,by rw [dist_comm]; exact (hPair u).trans_lt hDist⟩
  · intro u hu
    exact mem_thickening_iff.mpr ⟨g u,hu,(hPair u).trans_lt hDist⟩

theorem compact_ghp_nonneg (X Y : CompactPointedMeasured) :
    0 ≤ compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  apply le_csInf (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)
  rintro _ ⟨m,_,rfl⟩
  exact CompactMeasuredComparison.ghp_cost_nonneg X Y m

/-- An isometry preserving the full measures bounds the compact GHP
distance by the displacement of the marked root. -/
theorem compact_ghp_le_root_dist_of_measured_isometry (X Y : CompactPointedMeasured)
    (e : X ≃ᵢ Y) (hMass : X.measure.map e = Y.measure) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured ≤ dist (e X.root) Y.root := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  let _ : Nonempty X := ⟨X.root⟩
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox (id : X → X) e r hr (by
    intro x y
    simp [e.isometry.dist_eq, hr.le])
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let l : X → X ⊕ Y := Sum.inl
  let t : Y → X ⊕ Y := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq fun _ _ => rfl
  have ht : Isometry t := Isometry.of_dist_eq fun _ _ => rfl
  have hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m := ⟨hl,ht⟩
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun u => @borel (X ⊕ Y) u) (compact_compatible_sum_topology X Y m hm).symm⟩
  have hPair (x : X) : dist (l x) (t (e x)) = r := Metric.glueDist_glued_points id e r x
  have hRoots : dist (l X.root) (t Y.root) ≤ dist (e X.root) Y.root + r := by
    calc
      _ ≤ dist (l X.root) (t (e X.root)) + dist (t (e X.root)) (t Y.root) :=
        dist_triangle _ _ _
      _ = _ := by rw [hPair, ht.dist_eq, add_comm]
  have hH : hausdorffDist (range l) (range t) ≤ r := by
    apply hausdorffDist_le_of_mem_dist hr.le
    · rintro _ ⟨x,rfl⟩
      exact ⟨t (e x), mem_range_self _, (hPair x).le⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨l x, mem_range_self _, by rw [dist_comm, hPair]⟩
  have hμ : X.measure.map (t ∘ e) = Y.measure.map t := by
    rw [← Measure.map_map ht.continuous.measurable e.isometry.continuous.measurable, hMass]
  have hLP := levyProkhorovDist_le_of_same_measure_pairing X.measure l (t ∘ e)
    hl.continuous.measurable (ht.continuous.measurable.comp e.isometry.continuous.measurable)
    r hr.le (fun x => (hPair x).le)
  rw [hμ] at hLP
  have hUpper : compactGHP X.toPointedMeasured Y.toPointedMeasured ≤
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m :=
    csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y) ⟨m,hm,rfl⟩
  have hCost : commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m ≤
      dist (e X.root) Y.root + (r + r + r) := by
    change dist (l X.root) (t Y.root) + hausdorffDist (range l) (range t) +
      levyProkhorovDist (X.measure.map l) (Y.measure.map t) ≤ _
    linarith
  exact hUpper.trans (hCost.trans_eq (by dsimp [r]; ring))

/-- An actual rooted measured isometry makes the compact GHP cost zero. -/
theorem compact_ghp_zero_of_rooted_measured_isometry (X Y : CompactPointedMeasured)
    (h : RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured = 0 := by
  obtain ⟨e,he,hMass⟩ := h
  have hUpper := compact_ghp_le_root_dist_of_measured_isometry X Y e hMass
  rw [he, dist_self] at hUpper
  exact le_antisymm hUpper (compact_ghp_nonneg X Y)

theorem compact_ghp_eq_zero_iff (X Y : CompactPointedMeasured) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured = 0 ↔
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured :=
  ⟨rooted_measured_isometry_of_compact_ghp_zero X Y, compact_ghp_zero_of_rooted_measured_isometry X Y⟩

end WP.V5.MeasuredGeometry
