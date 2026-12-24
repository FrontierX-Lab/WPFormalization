import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonArea.PieceMeasurable

/-! The literal unrenormalized sum of triangle-area contributions on the
actual common pieces. Removed descendant pieces have zero restricted ball
area because their ENTIRE physical image lies beyond the barrier. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftCommonArea
open MeasureTheory Set Metric Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

def commonArea (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (G : GraftMetricRegularity (starData d c)) : Measure (GraftedSurface (starData d c) G) :=
  Measure.sum (fun v : Carrier d c a => triangleArea.map (graftPiece (starData d c) G (embed d c a v)))

theorem actual_ball_area_common_pieces (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (G : GraftMetricRegularity (starData d c)) (r : ℝ) (hr : 0<r)
    (hbar : ∀ z : GraftRawPoint (starData d c), ActiveBelow d c a z.1 →
      3*r<dist (graftedAreaRoot _ G) (graftProjection _ G z)) :
    (graftedArea (starData d c) G).restrict (Metric.closedBall (graftedAreaRoot _ G) r)=
      (commonArea d c a G).restrict (Metric.closedBall (graftedAreaRoot _ G) r) := by
  classical
  let s : Set (GraftVertex (starData d c)) := {v | ¬ActiveBelow d c a v}
  let m := fun v : GraftVertex (starData d c) =>
    (triangleArea.map (graftPiece (starData d c) G v)).restrict (Metric.closedBall (graftedAreaRoot _ G) r)
  have hz (v : ↥sᶜ) : m v.val=0 := by
    have hv : ActiveBelow d c a v.val := Classical.not_not.mp v.property
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.map_apply (actual_graftPiece_measurable _ G v.val) isClosed_closedBall.measurableSet]
    have he : graftPiece (starData d c) G v.val ⁻¹' Metric.closedBall (graftedAreaRoot _ G) r=∅ := by
      ext z
      simp only [mem_preimage,Metric.mem_closedBall,mem_empty_iff_false,iff_false]
      intro hd
      have hb := hbar (v.val,z) hv
      change 3*r<dist (graftedAreaRoot _ G) (graftPiece (starData d c) G v.val z) at hb
      rw [dist_comm] at hd
      linarith
    rw [he,measure_empty]
  have hzero : Measure.sum (fun v : ↥sᶜ => m v.val)=0 := by
    have he : (fun v : ↥sᶜ => m v.val)=(fun _ => 0) := funext hz
    rw [he]
    simp only [Measure.sum_zero]
  have hs := Measure.sum_add_sum_compl s m
  rw [hzero,add_zero] at hs
  have hc : Measure.sum (fun v : Carrier d c a => m (embed d c a v))=
      Measure.sum (fun v : s => m v.val) :=
    Measure.sum_comp_equiv (actualCommonRegionEquiv d c a) (fun v : s => m v.val)
  rw [graftedArea,Measure.restrict_sum _ isClosed_closedBall.measurableSet,
    commonArea,Measure.restrict_sum _ isClosed_closedBall.measurableSet]
  exact hs.symm.trans hc.symm

end WP.V5.Brownian.BC.GraftCommonArea
