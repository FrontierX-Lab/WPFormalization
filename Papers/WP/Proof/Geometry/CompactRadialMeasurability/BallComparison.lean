import Papers.WP.Proof.Geometry.V5PointedMeasured
import Papers.WP.Proof.Geometry.CompactMeasuredComparison

/-! A genuine radial mass comparison under the original compatible-sum GHP
cost. This is a proof from the actual finite Prokhorov definition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

@[instance_reducible] def originalSumBorel (X Y : PointedMeasured) : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)

theorem originalSumBorel_of_open_preimages (X Y : PointedMeasured) (S : Set (X ⊕ Y))
    (hX : IsOpen ((Sum.inl : X → X ⊕ Y) ⁻¹' S))
    (hY : IsOpen ((Sum.inr : Y → X ⊕ Y) ⁻¹' S)) :
    @MeasurableSet (X ⊕ Y) (originalSumBorel X Y) S := by
  let _ : MeasurableSpace (X ⊕ Y) := originalSumBorel X Y
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  exact (isOpen_sum_iff.mpr ⟨hX,hY⟩).measurableSet

theorem originalSumBorel_closedBall_image (X Y : PointedMeasured) (r : ℝ) :
    @MeasurableSet (X ⊕ Y) (originalSumBorel X Y)
      ((Sum.inl : X → X ⊕ Y) '' closedBall X.root r) := by
  let _ : MeasurableSpace (X ⊕ Y) := originalSumBorel X Y
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  exact (isClosedMap_inl _ isClosed_closedBall).measurableSet

theorem originalSumBorel_inl_measurable (X Y : PointedMeasured) :
    @Measurable X (X ⊕ Y) X.measurable (originalSumBorel X Y) Sum.inl := by
  let _ : MeasurableSpace (X ⊕ Y) := originalSumBorel X Y
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  exact continuous_inl.measurable

theorem originalSumBorel_inr_measurable (X Y : PointedMeasured) :
    @Measurable Y (X ⊕ Y) Y.measurable (originalSumBorel X Y) Sum.inr := by
  let _ : MeasurableSpace (X ⊕ Y) := originalSumBorel X Y
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  exact continuous_inr.measurable

theorem ball_mass_le_of_common_cost_lt (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (r ε : ℝ) (hε : 0 < ε)
    (hcost : commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m < ε) :
    X.measure (closedBall X.root r) ≤ Y.measure (closedBall Y.root (r + 2 * ε)) +
      ENNReal.ofReal ε := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := originalSumBorel X.toPointedMeasured Y.toPointedMeasured
  obtain ⟨hX, hY⟩ := hm
  let _ : OpensMeasurableSpace (X ⊕ Y) := ⟨by
    change MeasurableSpace.generateFrom {S : Set (X ⊕ Y) | IsOpen S} ≤
      originalSumBorel X.toPointedMeasured Y.toPointedMeasured
    apply MeasurableSpace.generateFrom_le
    intro S hS
    exact originalSumBorel_of_open_preimages X.toPointedMeasured Y.toPointedMeasured S
      (hS.preimage hX.continuous) (hS.preimage hY.continuous)⟩
  let μ : Measure (X ⊕ Y) := X.measure.map (Sum.inl : X → X ⊕ Y)
  let ν : Measure (X ⊕ Y) := Y.measure.map (Sum.inr : Y → X ⊕ Y)
  have hroot : dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) < ε := by
    have hH : 0 ≤ hausdorffDist (range (Sum.inl : X → X ⊕ Y))
        (range (Sum.inr : Y → X ⊕ Y)) := hausdorffDist_nonneg
    have hL : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + _ + levyProkhorovDist μ ν < ε at hcost
    linarith
  have hLP : levyProkhorovDist μ ν < ε := by
    have hH : 0 ≤ hausdorffDist (range (Sum.inl : X → X ⊕ Y))
        (range (Sum.inr : Y → X ⊕ Y)) := hausdorffDist_nonneg
    have hR : 0 ≤ dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) := dist_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + _ + levyProkhorovDist μ ν < ε at hcost
    linarith
  have heLP : levyProkhorovEDist μ ν < ENNReal.ofReal ε := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
    simpa only [levyProkhorovDist, ENNReal.toReal_ofReal hε.le] using hLP
  let B : Set (X ⊕ Y) := Sum.inl '' closedBall X.root r
  have hB : MeasurableSet B :=
    originalSumBorel_closedBall_image X.toPointedMeasured Y.toPointedMeasured r
  have hμ : μ B = X.measure (closedBall X.root r) := by
    rw [show μ = X.measure.map (Sum.inl : X → X ⊕ Y) from rfl,
      Measure.map_apply (originalSumBorel_inl_measurable X.toPointedMeasured Y.toPointedMeasured) hB]
    congr 1
    exact Set.preimage_image_eq _ hX.injective
  have hT : MeasurableSet (thickening ε B) := isOpen_thickening.measurableSet
  have hν : ν (thickening ε B) ≤ Y.measure (closedBall Y.root (r + 2 * ε)) := by
    rw [show ν = Y.measure.map (Sum.inr : Y → X ⊕ Y) from rfl,
      Measure.map_apply (originalSumBorel_inr_measurable X.toPointedMeasured Y.toPointedMeasured) hT]
    apply measure_mono
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.mp hy
    obtain ⟨x, hx, rfl⟩ := hw
    have h1 := dist_triangle (Sum.inr y : X ⊕ Y) (Sum.inl x) (Sum.inr Y.root)
    have h2 := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inl X.root) (Sum.inr Y.root)
    rw [hY.dist_eq] at h1
    rw [hX.dist_eq] at h2
    change dist x X.root ≤ r at hx
    change dist y Y.root ≤ r + 2 * ε
    linarith
  have h := left_measure_le_of_levyProkhorovEDist_lt heLP hB
  rw [ENNReal.toReal_ofReal hε.le, hμ] at h
  exact h.trans (add_le_add hν le_rfl)

theorem ball_mass_le_of_compactGHP_lt (X Y : CompactPointedMeasured)
    (r ε : ℝ) (hε : 0 < ε)
    (hcost : compactGHP X.toPointedMeasured Y.toPointedMeasured < ε) :
    X.measure (closedBall X.root r) ≤ Y.measure (closedBall Y.root (r + 2 * ε)) +
      ENNReal.ofReal ε := by
  obtain ⟨d, ⟨m, hm, rfl⟩, hd⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp hcost
  exact ball_mass_le_of_common_cost_lt X Y m hm r ε hε hd

end WP.V5.MeasuredGeometry.RadialClass
