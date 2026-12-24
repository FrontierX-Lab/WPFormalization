import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Atlas
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Geometry.ConformalNormal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- First-chart cells: multiplicity of an atlas never changes total area. -/
def chartCell (A : CountableAtlas M) (i : ℕ) : Set M :=
  (A.chart i).source \ ⋃ j : Fin i, (A.chart j.val).source

/-- The same cells in their actual complex coordinate, with no inverse
used outside its open target. -/
def coordinateCell (A : CountableAtlas M) (i : ℕ) : Set ℂ :=
  (A.chart i).target \ ⋃ j : Fin i, ((A.chart i).symm.trans (A.chart j.val)).source

theorem chartCell_measurable [MeasurableSpace M] [BorelSpace M] (A : CountableAtlas M) (i : ℕ) :
    MeasurableSet (chartCell A i) :=
  (A.chart i).open_source.measurableSet.diff
    (MeasurableSet.iUnion fun j => (A.chart j.val).open_source.measurableSet)

theorem coordinateCell_measurable (A : CountableAtlas M) (i : ℕ) :
    MeasurableSet (coordinateCell A i) :=
  (A.chart i).open_target.measurableSet.diff
    (MeasurableSet.iUnion fun j =>
      ((A.chart i).symm.trans (A.chart j.val)).open_source.measurableSet)

theorem coordinateCell_subset (A : CountableAtlas M) (i : ℕ) :
    coordinateCell A i ⊆ (A.chart i).target := sdiff_subset

theorem point_mem_first_cell (A : CountableAtlas M) (p : M) :
    p ∈ chartCell A (chartIndex A p) := by
  classical
  refine ⟨chartIndex_mem A p, ?_⟩
  intro hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  exact Nat.find_min (A.cover p) j.isLt hj

theorem chartCell_pairwiseDisjoint (A : CountableAtlas M) :
    Pairwise (fun i j => Disjoint (chartCell A i) (chartCell A j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hpj.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hpi.1⟩)
  · exact hpi.2 (mem_iUnion.mpr ⟨⟨j, hlt⟩, hpj.1⟩)

theorem coordinateCell_at (A : CountableAtlas M) (i : ℕ) (p : M)
    (hp : p ∈ (A.chart i).source) :
    (A.chart i) p ∈ coordinateCell A i ↔ p ∈ chartCell A i := by
  simp only [coordinateCell, chartCell, mem_sdiff, mem_iUnion,
    OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.symm_source, (A.chart i).map_source hp,
    (A.chart i).left_inv hp, true_and, hp]

def coordinateArea {A : CountableAtlas M} (w : AtlasWeight M A) (i : ℕ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (w.weight i z))

variable [MeasurableSpace M] [BorelSpace M]

/-- Area is DEFINED from the SAME metric weights and Lebesgue area, not
supplied as an arbitrary measure in a normal geometry record. -/
def areaMeasure {A : CountableAtlas M} (w : AtlasWeight M A) : Measure M :=
  Measure.sum fun i => Measure.map (A.chart i).symm
    ((coordinateArea w i).restrict (coordinateCell A i))

theorem inverse_aemeasurable {A : CountableAtlas M} (w : AtlasWeight M A) (i : ℕ) :
    AEMeasurable (A.chart i).symm
      ((coordinateArea w i).restrict (coordinateCell A i)) :=
  ((A.chart i).continuousOn_symm.mono (coordinateCell_subset A i)).aemeasurable
    (coordinateCell_measurable A i)

theorem areaMeasure_apply {A : CountableAtlas M} (w : AtlasWeight M A)
    (s : Set M) (hs : MeasurableSet s) :
    areaMeasure w s = ∑' i, ((coordinateArea w i).restrict (coordinateCell A i))
      ((A.chart i).symm ⁻¹' s) := by
  rw [areaMeasure, Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  exact Measure.map_apply_of_aemeasurable (inverse_aemeasurable w i) hs

end WP.V5.Geometry.ConformalNormal
