import Papers.WP.Proof.Spectral.NormalWeakH1.ChartMeasure
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalAnalysis
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

variable (X : ProperPointedMeasured) (G : ConformalRealization X)

/-- The original area and ordinary Lebesgue measure have exactly the same
null assertions in each original chart, because its coordinate density is
strictly positive on the actual target. -/
theorem normal_area_chart_volume_ae_iff (i : ℕ) (P : X → Prop) :
    letI := G.charts
    let e := G.atlas.chart i
    (∀ᵐ p ∂X.measure.restrict e.source, P p) ↔
      ∀ᵐ z ∂volume.restrict e.target, P (e.symm z) := by
  let _ := G.charts
  let _ := G.analytic
  intro e
  let w := G.weight.weight i
  have hMeas : AEMeasurable (fun z ↦ ENNReal.ofReal (w z)) (volume.restrict e.target) :=
    ((G.weight.continuous i).aemeasurable e.open_target.measurableSet).ennreal_ofReal
  have hTransfer : (∀ᵐ p ∂(areaMeasure G.weight).restrict e.source, P p) ↔
      (∀ᵐ z ∂(coordinateArea G.weight i).restrict e.target, P (e.symm z)) :=
    normal_area_chart_ae_iff G.atlas G.weight i P
  rw [G.area_eq, hTransfer, coordinateArea, restrict_withDensity e.open_target.measurableSet,
    ae_withDensity_iff' hMeas]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem e.open_target.measurableSet] with z hz hzT
    exact hz (ENNReal.ofReal_pos.mpr (G.weight.positive i z hzT)).ne'
  · exact fun h => h.mono (fun _ hz _ => hz)

include G in
/-- The actual conformal area has full support on the original surface. -/
theorem normal_area_isOpenPosMeasure : X.measure.IsOpenPosMeasure := by
  let _ := G.charts
  let _ := G.analytic
  constructor
  intro U hU hNE hNull
  obtain ⟨p, hp⟩ := hNE
  obtain ⟨i, hi⟩ := G.atlas.cover p
  let e := G.atlas.chart i
  let A := e.target ∩ e.symm ⁻¹' U
  have hA : IsOpen A := e.isOpen_inter_preimage_symm hU
  have hAz : e p ∈ A := ⟨e.map_source hi, by simpa only [mem_preimage, e.left_inv hi] using hp⟩
  have hAe : ∀ᵐ z ∂volume.restrict e.target, e.symm z ∉ U :=
    (normal_area_chart_volume_ae_iff X G i (fun q => q ∉ U)).mp
      (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hNull))
  have hAae : ∀ᵐ z ∂volume.restrict A, z ∉ A :=
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hAe).mono (fun _ hz h => hz h.2)
  have hzero : volume A = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact (ae_restrict_iff' hA.measurableSet).mp hAae |>.mono (fun _ hz hm => hz hm hm)
  exact hA.measure_ne_zero volume ⟨e p, hAz⟩ hzero

end WP.V5.Spectral.NormalWeakH1
