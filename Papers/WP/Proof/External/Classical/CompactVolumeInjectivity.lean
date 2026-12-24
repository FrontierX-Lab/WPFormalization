import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.DistinctOriginalLoopIterates
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalReturnComparison

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity.Classical

open MetricConstruction

/-- The compact two-dimensional Cheeger–Gromov–Taylor estimate for the
original path metric, area measure, and exponential. -/
theorem compact_volume_injectivity_comparison : CompactVolumeInjectivityTarget := by
  intro K r v hK hr hv hSmall X G hCompact _hConnected hCurv p hVolume
  let _ : CompactSpace X := hCompact
  let _ := G.charts
  let _ := G.analytic
  have hKr := mul_pos hr (Real.sqrt_pos.mpr hK)
  have hRshort : Real.sqrt K * (2 * r) < Real.pi := by
    nlinarith only [hSmall, hKr]
  apply cgtRadiusBound_le_original_injectivityRadius_of_simple_loop_preimages X G hK hr hv
    hSmall hCurv p hVolume
  intro l u γ hl hγ hReturn hLength hSimple N hN
  let w := G.weight
  have hC : IsC1Curve G.atlas γ := ⟨hγ.1.1, fun i => (hγ.1.2 i).1.of_le (by simp)⟩
  have hSpeed : Real.sqrt (pointWeight w p) * ‖u‖ = 2 * l := by
    apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp
    rw [← hLength, original_curveLength_eq_intervalIntegral w hC]
    simp [initialGeodesic_curveSpeed_eq w hγ G.smooth]
  have hBudget : (N : ℝ) * (Real.sqrt (pointWeight w p) * ‖u‖) < r := hSpeed.symm ▸ hN
  obtain ⟨x, hInj, hPre⟩ := exists_distinct_iterates_of_original_simple_geodesic w
    G.smooth G.complete_geodesics hK hr hRshort hCurv hγ hReturn hSimple hBudget
  refine ⟨fun i => x i, ?_, fun i => (hPre i i.isLt.le).1, fun i => (hPre i i.isLt.le).2⟩
  intro i j he
  exact Fin.ext (hInj i.isLt.le j.isLt.le he)

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity.Classical
