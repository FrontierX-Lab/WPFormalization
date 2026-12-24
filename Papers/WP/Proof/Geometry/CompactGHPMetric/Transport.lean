import Papers.WP.Proof.Geometry.CompactGHPMetric.Pairing
import Papers.WP.Proof.Geometry.CompactBallRestriction.RestrictedProkhorov

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry

/-- Isometric embedding of both physical measures preserves their full
Lévy–Prokhorov distance. -/
theorem levyProkhorovDist_map_isometry_eq
    {U V : Type*} [MetricSpace U] [MetricSpace V]
    [MeasurableSpace U] [MeasurableSpace V] [BorelSpace U] [BorelSpace V]
    (f : U → V) (hf : Isometry f) (hM : MeasurableEmbedding f) (μ ν : Measure U) :
    levyProkhorovDist (μ.map f) (ν.map f) = levyProkhorovDist μ ν := by
  apply congrArg ENNReal.toReal
  apply le_antisymm ?_ (CompactBallRestriction.levyProkhorovEDist_le_map_isometry f hf hM μ ν)
  apply levyProkhorovEDist_le_of_forall
  intro ε S hε _ hS
  rw [hM.map_apply, hM.map_apply, hM.map_apply, hM.map_apply]
  have hPre : thickening ε.toReal (f ⁻¹' S) ⊆ f ⁻¹' thickening ε.toReal S := by
    intro u hu
    obtain ⟨v,hv,hDist⟩ := mem_thickening_iff.mp hu
    exact mem_thickening_iff.mpr ⟨f v,hv,by simpa only [hf.dist_eq] using hDist⟩
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt hε (hM.measurable hS)).trans
      (add_le_add (measure_mono hPre) le_rfl),
    (right_measure_le_of_levyProkhorovEDist_lt hε (hM.measurable hS)).trans
      (add_le_add (measure_mono hPre) le_rfl)⟩

def ambientCompactGHPCost {V : Type*} [MetricSpace V] [MeasurableSpace V]
    (X Y : CompactPointedMeasured) (f : X → V) (g : Y → V) : ℝ :=
  dist (f X.root) (g Y.root) + hausdorffDist (range f) (range g) +
    levyProkhorovDist (X.measure.map f) (Y.measure.map g)

def ambientCompactGPCost {V : Type*} [MetricSpace V] [MeasurableSpace V]
    (X Y : CompactPointedMeasured) (f : X → V) (g : Y → V) : ℝ :=
  dist (f X.root) (g Y.root) + levyProkhorovDist (X.measure.map f) (Y.measure.map g)

/-- The original compatible-sum costs are unchanged by embedding their
union isometrically in a larger ambient metric. -/
theorem common_ambient_costs_eq_of_isometry {V : Type*} [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y))
    (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (f : X ⊕ Y → V)
    (hf : let _ : MetricSpace (X ⊕ Y) := m; Isometry f) :
    commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m =
      ambientCompactGHPCost X Y (f ∘ Sum.inl) (f ∘ Sum.inr) ∧
    commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m =
      ambientCompactGPCost X Y (f ∘ Sum.inl) (f ∘ Sum.inr) := by
  let _ : CompactSpace X := X.compact
  let _ : CompactSpace Y := Y.compact
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : CompactSpace (X ⊕ Y) := by
    change @CompactSpace (X ⊕ Y) m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    rw [compact_compatible_sum_topology X Y m hm]
    infer_instance
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun u => @borel (X ⊕ Y) u) (compact_compatible_sum_topology X Y m hm).symm⟩
  have hIso : Isometry f := hf
  have hE : MeasurableEmbedding f := (hIso.continuous.isClosedEmbedding hIso.injective).measurableEmbedding
  let l : X → X ⊕ Y := Sum.inl
  let r : Y → X ⊕ Y := Sum.inr
  have hL : Isometry l := hm.1
  have hR : Isometry r := hm.2
  have hMass : levyProkhorovDist (X.measure.map (f ∘ l)) (Y.measure.map (f ∘ r)) =
      levyProkhorovDist (X.measure.map l) (Y.measure.map r) := by
    rw [← Measure.map_map hE.measurable hL.continuous.measurable,
      ← Measure.map_map hE.measurable hR.continuous.measurable,
      levyProkhorovDist_map_isometry_eq f hIso hE]
  constructor
  · change ambientCompactGHPCost X Y l r = ambientCompactGHPCost X Y (f ∘ l) (f ∘ r)
    unfold ambientCompactGHPCost
    simp only [Function.comp_apply, hIso.dist_eq, range_comp, Metric.hausdorffDist_image hIso, hMass]
  · change ambientCompactGPCost X Y l r = ambientCompactGPCost X Y (f ∘ l) (f ∘ r)
    unfold ambientCompactGPCost
    simp only [Function.comp_apply, hIso.dist_eq, hMass]

/-- The original compatible-sum cost has the same value in a larger
ambient metric whenever the union is embedded isometrically. -/
theorem common_ambient_cost_eq_of_isometry {V : Type*} [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y))
    (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (f : X ⊕ Y → V)
    (hf : let _ : MetricSpace (X ⊕ Y) := m; Isometry f) :
    commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m =
      ambientCompactGHPCost X Y (f ∘ Sum.inl) (f ∘ Sum.inr) :=
  (common_ambient_costs_eq_of_isometry X Y m hm f hf).1

end WP.V5.MeasuredGeometry
