import Papers.WP.Proof.Geometry.CompactGHPMetric.ZeroAlignment
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.MeasuredGeometry

/-- A compatible metric on the disjoint sum of two compact carriers
induces its original disjoint-union topology. This identifies the
Borel structure in the original cost with the ambient metric Borel sets. -/
theorem compact_compatible_sum_topology (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m) :
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSum : TopologicalSpace (X ⊕ Y)) := by
  let _ : CompactSpace X := X.compact
  let _ : CompactSpace Y := Y.compact
  let T₀ : TopologicalSpace (X ⊕ Y) := instTopologicalSpaceSum
  let T : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hCompact : @CompactSpace (X ⊕ Y) T₀ := by infer_instance
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := T
  have hT2 : @T2Space (X ⊕ Y) T := inferInstance
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hr : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  have hC : @Continuous (X ⊕ Y) (X ⊕ Y) T₀ T (Equiv.refl (X ⊕ Y)) :=
    continuous_sum_dom.mpr ⟨hl.continuous, hr.continuous⟩
  have hInv : @Continuous (X ⊕ Y) (X ⊕ Y) T T₀ id :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 (X ⊕ Y) (X ⊕ Y) T₀ T hCompact hT2
      (Equiv.refl (X ⊕ Y)) hC
  exact le_antisymm ((@continuous_id_iff_le (X ⊕ Y) T T₀).mp hInv)
    ((@continuous_id_iff_le (X ⊕ Y) T₀ T).mp hC)

/-- Vanishing original whole-carrier GHP cost forces preservation of the
entire original finite area by the same rooted isometry. Both masses may
be zero, and no support restriction is used. -/
theorem rooted_measured_isometry_of_compact_ghp_zero (X Y : CompactPointedMeasured)
    (hZero : compactGHP X.toPointedMeasured Y.toPointedMeasured = 0) :
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured := by
  obtain ⟨e,he,hAlign⟩ := compact_ghp_zero_alignment X Y hZero
  refine ⟨e,he,?_⟩
  let _ : CompactSpace X := X.compact
  let _ : CompactSpace Y := Y.compact
  let _ : IsFiniteMeasure X.measure := X.finite
  let _ : IsFiniteMeasure Y.measure := Y.finite
  let μ : Measure Y := X.measure.map e
  let ν : Measure Y := Y.measure
  have heMeas : Measurable e := e.isometry.continuous.measurable
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hLP : levyProkhorovEDist μ ν = 0 := by
    apply le_antisymm ?_ bot_le
    apply levyProkhorovEDist_le_of_forall
    intro ε S hε hεt hS
    let η := ε.toReal / 2
    have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt.ne
    have hη : 0 < η := half_pos hεR
    obtain ⟨r,hr,m,hm,hcost,halign⟩ := hAlign η hη
    have hre : ENNReal.ofReal r ≤ ε := by
      rw [← ENNReal.ofReal_toReal hεt.ne]
      exact ENNReal.ofReal_le_ofReal (hr.2.le.trans (half_le_self hεR.le))
    let _ : MetricSpace (X ⊕ Y) := m
    let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
    let _ : BorelSpace (X ⊕ Y) :=
      ⟨congrArg (fun t => @borel (X ⊕ Y) t) (compact_compatible_sum_topology X Y m hm).symm⟩
    let l : X → X ⊕ Y := Sum.inl
    let t : Y → X ⊕ Y := Sum.inr
    have hl : Isometry l := hm.1
    have ht : Isometry t := hm.2
    have hLM : MeasurableEmbedding l := (hl.continuous.isClosedEmbedding hl.injective).measurableEmbedding
    have hTM : MeasurableEmbedding t := (ht.continuous.isClosedEmbedding ht.injective).measurableEmbedding
    let a : Measure (X ⊕ Y) := X.measure.map l
    let b : Measure (X ⊕ Y) := Y.measure.map t
    let _ : IsFiniteMeasure a := Measure.isFiniteMeasure_map _ _
    let _ : IsFiniteMeasure b := Measure.isFiniteMeasure_map _ _
    change dist (l X.root) (t Y.root) + hausdorffDist (range l) (range t) + levyProkhorovDist a b < r at hcost
    have hR : 0 ≤ dist (l X.root) (t Y.root) := dist_nonneg
    have hH : 0 ≤ hausdorffDist (range l) (range t) := hausdorffDist_nonneg
    have hDist : levyProkhorovDist a b < r := by linarith
    have hED : levyProkhorovEDist a b < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_lt_top a b).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hDist
    constructor
    · have H := left_measure_le_of_levyProkhorovEDist_lt hED
        (hLM.measurableSet_image.mpr (heMeas hS))
      change (X.measure.map l) (l '' (e ⁻¹' S)) ≤
        (Y.measure.map t) (thickening (ENNReal.ofReal r).toReal (l '' (e ⁻¹' S))) + ENNReal.ofReal r at H
      rw [hLM.map_apply, hTM.map_apply, preimage_image_eq _ hl.injective,
        ENNReal.toReal_ofReal hr.1.le] at H
      change X.measure.map e S ≤ _
      rw [Measure.map_apply heMeas hS]
      refine H.trans (add_le_add (measure_mono ?_) hre)
      intro y hy
      obtain ⟨_,⟨x,hx,rfl⟩,hNear⟩ := mem_thickening_iff.mp hy
      have hxy : dist (l x) (t y) < r := by rwa [dist_comm]
      have ha : dist (e x) y < η := halign x y hxy.le
      exact mem_thickening_iff.mpr ⟨e x,hx,by rw [dist_comm]; exact ha.trans (half_lt_self hεR)⟩
    · have H := right_measure_le_of_levyProkhorovEDist_lt hED (hTM.measurableSet_image.mpr hS)
      change (Y.measure.map t) (t '' S) ≤
        (X.measure.map l) (thickening (ENNReal.ofReal r).toReal (t '' S)) + ENNReal.ofReal r at H
      rw [hTM.map_apply, hLM.map_apply, preimage_image_eq _ ht.injective,
        ENNReal.toReal_ofReal hr.1.le] at H
      change Y.measure S ≤ X.measure.map e (thickening ε.toReal S) + ε
      rw [Measure.map_apply heMeas isOpen_thickening.measurableSet]
      refine H.trans (add_le_add (measure_mono ?_) hre)
      intro x hx
      obtain ⟨_,⟨y,hy,rfl⟩,hNear⟩ := mem_thickening_iff.mp hx
      have ha : dist (e x) y < η := halign x y hNear.le
      exact mem_thickening_iff.mpr ⟨y,hy,ha.trans (half_lt_self hεR)⟩
  have hEq : μ = ν := by
    refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun A hA => ?_) ?_
    · rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]
    · exact measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed hLP hA
        ⟨1,Real.zero_lt_one,measure_ne_top μ _⟩ ⟨1,Real.zero_lt_one,measure_ne_top ν _⟩
    · exact measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed hLP isClosed_univ
        ⟨1,Real.zero_lt_one,measure_ne_top μ _⟩ ⟨1,Real.zero_lt_one,measure_ne_top ν _⟩
  exact hEq

end WP.V5.MeasuredGeometry
