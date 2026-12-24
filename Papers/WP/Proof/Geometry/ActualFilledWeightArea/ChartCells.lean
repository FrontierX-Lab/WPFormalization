import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Area

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal Set MeasureTheory
open scoped ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
lemma coordinateCell_inverse (A : CountableAtlas M) (i : ℕ) :
    coordinateCell A i = (A.chart i).symm ⁻¹' chartCell A i ∩ (A.chart i).target := by
  ext z
  constructor
  · intro hz
    have ht := coordinateCell_subset A i hz
    refine ⟨?_,ht⟩
    apply (coordinateCell_at A i ((A.chart i).symm z) ((A.chart i).map_target ht)).mp
    rwa [(A.chart i).right_inv ht]
  · intro hz
    have h := (coordinateCell_at A i ((A.chart i).symm z) ((A.chart i).map_target hz.2)).mpr hz.1
    rwa [(A.chart i).right_inv hz.2] at h

lemma chart_cell_map_eq (A : CountableAtlas M) (w : AtlasWeight M A) (μ : Measure M)
    (hlocal : ∀i, Measure.map (A.chart i).symm ((coordinateArea w i).restrict (A.chart i).target) =
      μ.restrict (A.chart i).source) (i : ℕ) :
    Measure.map (A.chart i).symm ((coordinateArea w i).restrict (coordinateCell A i)) =
      μ.restrict (chartCell A i) := by
  have ha : AEMeasurable (A.chart i).symm ((coordinateArea w i).restrict (A.chart i).target) :=
    (A.chart i).continuousOn_symm.aemeasurable (A.chart i).open_target.measurableSet
  have hsub : chartCell A i ⊆ (A.chart i).source := sdiff_subset
  calc
    _ = (Measure.map (A.chart i).symm
        ((coordinateArea w i).restrict (A.chart i).target)).restrict (chartCell A i) := by
      rw [Measure.restrict_map_of_aemeasurable ha (chartCell_measurable A i),
        Measure.restrict_restrict' (A.chart i).open_target.measurableSet]
      rw [←coordinateCell_inverse]
    _ = (μ.restrict (A.chart i).source).restrict (chartCell A i) := by rw [hlocal]
    _ = _ := Measure.restrict_restrict_of_subset hsub

/-- A local coordinate identity gives the exact derived area. This proof
uses the actual first-chart partition, retaining arbitrary overlaps and
repeated atlas entries. -/
theorem derived_area_eq_of_local_maps (A : CountableAtlas M) (w : AtlasWeight M A)
    (μ : Measure M)
    (hlocal : ∀i, Measure.map (A.chart i).symm ((coordinateArea w i).restrict (A.chart i).target) =
      μ.restrict (A.chart i).source) : areaMeasure w = μ := by
  rw [areaMeasure]
  simp_rw [chart_cell_map_eq A w μ hlocal]
  rw [←Measure.restrict_iUnion (chartCell_pairwiseDisjoint A) (chartCell_measurable A)]
  have hcover : (⋃i,chartCell A i) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨chartIndex A p,point_mem_first_cell A p⟩
  rw [hcover,Measure.restrict_univ]
end WP.V5.Spectral.FilledWeightArea
