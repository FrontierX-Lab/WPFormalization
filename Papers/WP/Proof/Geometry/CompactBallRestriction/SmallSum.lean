import Papers.WP.Proof.Geometry.CompactBallRestriction.RestrictedProkhorov
import Papers.WP.Proof.Geometry.CompactMeasuredComparison
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Induced compatible metrics on the ORIGINAL two ball subtypes, and
isometric transport of their unnormalized measures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

def ballSumMap (X Y : PointedMeasured) (r : ℝ≥0) :
    closedBallSpace X r ⊕ closedBallSpace Y r → X ⊕ Y :=
  Sum.map Subtype.val Subtype.val

theorem ballSumMap_injective (X Y : PointedMeasured) (r : ℝ≥0) :
    Function.Injective (ballSumMap X Y r) :=
  Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩

@[instance_reducible] def ballSumMetric (X Y : PointedMeasured) (r : ℝ≥0) (m : MetricSpace (X ⊕ Y)) :
    MetricSpace (closedBallSpace X r ⊕ closedBallSpace Y r) :=
  MetricSpace.induced (ballSumMap X Y r) (ballSumMap_injective X Y r) m

theorem ballSumMetric_compatible (X Y : PointedMeasured) (r : ℝ≥0)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X Y m) :
    CompatibleSumMetric (closedBallSpace X r) (closedBallSpace Y r)
      (ballSumMetric X Y r m) := by
  obtain ⟨hX,hY⟩ := hm
  constructor
  · intro a b
    exact hX a.val b.val
  · intro a b
    exact hY a.val b.val

theorem ballSumMap_isometry (X Y : PointedMeasured) (r : ℝ≥0)
    (m : MetricSpace (X ⊕ Y)) :
    letI := m
    letI := ballSumMetric X Y r m
    Isometry (ballSumMap X Y r) := by
  intro a b
  rfl

theorem ballSumMap_measurableEmbedding_of_compact_balls (X Y : PointedMeasured) (r : ℝ≥0)
    [CompactSpace (closedBallSpace X r)] [CompactSpace (closedBallSpace Y r)] :
    @MeasurableEmbedding (closedBallSpace X r ⊕ closedBallSpace Y r)
      (X ⊕ Y) (borel _) (borel _) (ballSumMap X Y r) := by
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let _ : MeasurableSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := borel _
  let _ : BorelSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := ⟨rfl⟩
  have hc : Continuous (ballSumMap X Y r) :=
    continuous_subtype_val.sumMap continuous_subtype_val
  exact (hc.isClosedEmbedding
    (ballSumMap_injective X Y r)).measurableEmbedding

theorem ballSumMap_measurableEmbedding (X Y : CompactPointedMeasured) (r : ℝ≥0) :
    @MeasurableEmbedding (closedBallSpace X.toPointedMeasured r ⊕ closedBallSpace Y.toPointedMeasured r)
      (X ⊕ Y) (borel _) (borel _) (ballSumMap X.toPointedMeasured Y.toPointedMeasured r) := by
  let _ : CompactSpace (closedBallSpace X.toPointedMeasured r) := by
    change CompactSpace (closedBall X.root (r : ℝ))
    exact isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
  let _ : CompactSpace (closedBallSpace Y.toPointedMeasured r) := by
    change CompactSpace (closedBall Y.root (r : ℝ))
    exact isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
  exact ballSumMap_measurableEmbedding_of_compact_balls X.toPointedMeasured Y.toPointedMeasured r

theorem ballSumMap_left_measure (X Y : PointedMeasured) (r : ℝ≥0) :
    letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    letI : MeasurableSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := borel _
    (((closedBallSpace X r).measure.map Sum.inl).map (ballSumMap X Y r)) =
      (X.measure.restrict (closedBall X.root (r : ℝ))).map Sum.inl := by
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let _ : MeasurableSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := borel _
  let _ : BorelSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := ⟨rfl⟩
  have hc : Continuous (ballSumMap X Y r) :=
    continuous_subtype_val.sumMap continuous_subtype_val
  have hmap : Measurable (ballSumMap X Y r) := hc.measurable
  rw [Measure.map_map hmap
    continuous_inl.measurable, ←closedBallSpace_measure X r,
    Measure.map_map continuous_inl.measurable measurable_subtype_coe]
  rfl

theorem ballSumMap_right_measure (X Y : PointedMeasured) (r : ℝ≥0) :
    letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    letI : MeasurableSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := borel _
    (((closedBallSpace Y r).measure.map Sum.inr).map (ballSumMap X Y r)) =
      (Y.measure.restrict (closedBall Y.root (r : ℝ))).map Sum.inr := by
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let _ : MeasurableSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := borel _
  let _ : BorelSpace (closedBallSpace X r ⊕ closedBallSpace Y r) := ⟨rfl⟩
  have hc : Continuous (ballSumMap X Y r) :=
    continuous_subtype_val.sumMap continuous_subtype_val
  have hmap : Measurable (ballSumMap X Y r) := hc.measurable
  rw [Measure.map_map hmap
    continuous_inr.measurable, ←closedBallSpace_measure Y r,
    Measure.map_map continuous_inr.measurable measurable_subtype_coe]
  rfl

end WP.V5.MeasuredGeometry.CompactBallRestriction
