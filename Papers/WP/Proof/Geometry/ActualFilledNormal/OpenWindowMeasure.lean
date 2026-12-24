import Papers.WP.Proof.Geometry.ActualFilledNormal.OpenWindowUnion
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasMeasure

/-! Exact area transport glues on the same open domains as the original
coordinate maps. It is an equality of the full restricted measures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory

namespace WP.V5.Spectral.ActualFilledNormal

/-- The measure pushed forward by a glued map is the original target
measure on its whole open window when this holds on all physical pieces. -/
theorem openPartialHomeomorph_area_of_open_cover
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [Countable ι]
    (e : OpenPartialHomeomorph X Y) (f : ι → OpenPartialHomeomorph X Y)
    (hSrc : e.source = ⋃ i, (f i).source) (hTar : e.target = ⋃ i, (f i).target)
    (hFor : ∀ i, EqOn e (f i) (f i).source) (hBack : ∀ i, EqOn e.symm (f i).symm (f i).target)
    (μ : Measure X) (ν : Measure Y)
    (hArea : ∀ i, (μ.restrict (f i).source).map (f i) = ν.restrict (f i).target) :
    (μ.restrict e.source).map e = ν.restrict e.target := by
  let pushed := (μ.restrict e.source).map e
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable e.open_source.measurableSet
  have hPushed : pushed.restrict e.target = pushed := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ y ∂(μ.restrict e.source).map e, y ∈ e.target
    apply (ae_map_iff he e.open_target.measurableSet).mpr
    filter_upwards [ae_restrict_mem (μ := μ) e.open_source.measurableSet] with x hx using e.map_source hx
  have hEach (i : ι) : pushed.restrict (f i).target = ν.restrict (f i).target := by
    have hSrc' : (f i).source ⊆ e.source := hSrc.symm ▸ subset_iUnion (fun i => (f i).source) i
    have hSrcMeas : MeasurableSet (f i).source := (f i).open_source.measurableSet
    have hEq : (e : X → Y) ⁻¹' (f i).target =ᵐ[μ.restrict e.source] (f i).source := by
      filter_upwards [ae_restrict_mem (μ := μ) e.open_source.measurableSet] with x hx
      apply propext
      change e x ∈ (f i).target ↔ x ∈ (f i).source
      constructor
      · intro ht
        have hInv : (f i).symm (e x) = x := (hBack i ht).symm.trans (e.left_inv hx)
        rw [← hInv]
        exact (f i).map_target ht
      · intro hs
        rw [hFor i hs]
        exact (f i).map_source hs
    have hEq' : (e : X → Y) =ᵐ[μ.restrict (f i).source] (f i : X → Y) := by
      filter_upwards [ae_restrict_mem (μ := μ) hSrcMeas] with x hx using hFor i hx
    change ((μ.restrict e.source).map e).restrict (f i).target = _
    rw [Measure.restrict_map_of_aemeasurable he (f i).open_target.measurableSet,
      Measure.restrict_congr_set hEq,Measure.restrict_restrict_of_subset hSrc',
      Measure.map_congr hEq',hArea i]
  have hWhole := Measure.restrict_iUnion_congr.mpr hEach
  rw [← hTar,hPushed] at hWhole
  exact hWhole

end WP.V5.Spectral.ActualFilledNormal
