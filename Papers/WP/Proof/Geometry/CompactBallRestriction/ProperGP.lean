import Papers.WP.Proof.Geometry.CompactBallRestriction.SmallSum
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison

/-! Ball restriction for rooted GP uses only the true finite radial shell
mass. The ambient spaces are proper and may be noncompact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.MeasuredGeometry.CompactBallRestriction

theorem compactGP_ball_le_common_cost (X Y : ProperPointedMeasured)
    [IsFiniteMeasure X.measure] [IsFiniteMeasure Y.measure]
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (r : ℝ≥0) (δ : ℝ) (hδ : 0<δ)
    (hcost : commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m < δ) :
    compactGP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) ≤
      2*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := RadialClass.originalSumBorel X.toPointedMeasured Y.toPointedMeasured
  obtain ⟨iX,iY⟩ := hm
  let _ : OpensMeasurableSpace (X ⊕ Y) := ⟨by
    change MeasurableSpace.generateFrom {S : Set (X ⊕ Y) | IsOpen S} ≤
      RadialClass.originalSumBorel X.toPointedMeasured Y.toPointedMeasured
    apply MeasurableSpace.generateFrom_le
    intro S hS
    exact RadialClass.originalSumBorel_of_open_preimages X.toPointedMeasured Y.toPointedMeasured S
      (hS.preimage iX.continuous) (hS.preimage iY.continuous)⟩
  let μ : Measure (X ⊕ Y) := X.measure.map (Sum.inl : X → X ⊕ Y)
  let ν : Measure (X ⊕ Y) := Y.measure.map (Sum.inr : Y → X ⊕ Y)
  have hroot : dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) ≤ δ := by
    have hL : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + levyProkhorovDist μ ν < δ at hcost
    linarith
  have hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
    have hR : 0 ≤ dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) := dist_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + levyProkhorovDist μ ν < δ at hcost
    change (levyProkhorovEDist μ ν).toReal < (ENNReal.ofReal δ).toReal
    rw [ENNReal.toReal_ofReal hδ.le]
    change levyProkhorovDist μ ν < δ
    linarith
  have hμ : μ.restrict (closedBall (Sum.inl X.root : X ⊕ Y) r) =
      (X.measure.restrict (closedBall X.root (r : ℝ))).map Sum.inl := by
    rw [show μ = X.measure.map (Sum.inl : X → X ⊕ Y) from rfl,
      Measure.restrict_map (RadialClass.originalSumBorel_inl_measurable X.toPointedMeasured Y.toPointedMeasured)
        isClosed_closedBall.measurableSet]
    congr 2
    ext x
    simp only [mem_preimage,mem_closedBall,iX.dist_eq]
  have hν : ν.restrict (closedBall (Sum.inr Y.root : X ⊕ Y) r) =
      (Y.measure.restrict (closedBall Y.root (r : ℝ))).map Sum.inr := by
    rw [show ν = Y.measure.map (Sum.inr : Y → X ⊕ Y) from rfl,
      Measure.restrict_map (RadialClass.originalSumBorel_inr_measurable X.toPointedMeasured Y.toPointedMeasured)
        isClosed_closedBall.measurableSet]
    congr 2
    ext y
    simp only [mem_preimage,mem_closedBall,iY.dist_eq]
  have hsm : MeasurableSet (radialShell (Sum.inr Y.root : X ⊕ Y) r δ) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hshell : ν (radialShell (Sum.inr Y.root : X ⊕ Y) r δ) = Y.measure (radialShell Y.root r δ) := by
    rw [show ν = Y.measure.map (Sum.inr : Y → X ⊕ Y) from rfl,
      Measure.map_apply (RadialClass.originalSumBorel_inr_measurable X.toPointedMeasured Y.toPointedMeasured)
        hsm]
    congr 1
    ext y
    simp only [radialShell,mem_preimage,mem_sdiff,mem_closedBall,mem_ball,iY.dist_eq]
  have hrestricted := restricted_levyProkhorovEDist_le μ ν (Sum.inl X.root) (Sum.inr Y.root) r δ hδ hroot hLP
  rw [hμ,hν,hshell] at hrestricted
  let mb := ballSumMetric X.toPointedMeasured Y.toPointedMeasured r m
  have hb := ballSumMetric_compatible X.toPointedMeasured Y.toPointedMeasured r m ⟨iX,iY⟩
  have hcostball : commonAmbientGPCost (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) mb ≤ 2*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
    let _ : MetricSpace (closedBallSpace X.toPointedMeasured r ⊕ closedBallSpace Y.toPointedMeasured r) := mb
    let _ : TopologicalSpace (closedBallSpace X.toPointedMeasured r ⊕ closedBallSpace Y.toPointedMeasured r) := mb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let _ : MeasurableSpace (closedBallSpace X.toPointedMeasured r ⊕ closedBallSpace Y.toPointedMeasured r) :=
      RadialClass.originalSumBorel (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r)
    let _ : OpensMeasurableSpace (closedBallSpace X.toPointedMeasured r ⊕ closedBallSpace Y.toPointedMeasured r) := ⟨by
      change MeasurableSpace.generateFrom {S | IsOpen S} ≤ RadialClass.originalSumBorel _ _
      apply MeasurableSpace.generateFrom_le
      intro S hS
      exact RadialClass.originalSumBorel_of_open_preimages _ _ S
        (hS.preimage hb.1.continuous) (hS.preimage hb.2.continuous)⟩
    let f := ballSumMap X.toPointedMeasured Y.toPointedMeasured r
    have hf : Isometry f := ballSumMap_isometry X.toPointedMeasured Y.toPointedMeasured r m
    let _ : CompactSpace (closedBallSpace X.toPointedMeasured r) := (X.closedBall r).compact
    let _ : CompactSpace (closedBallSpace Y.toPointedMeasured r) := (Y.closedBall r).compact
    have hfm : MeasurableEmbedding f :=
      ballSumMap_measurableEmbedding_of_compact_balls X.toPointedMeasured Y.toPointedMeasured r
    have hp := levyProkhorovEDist_le_map_isometry f hf hfm
      ((closedBallSpace X.toPointedMeasured r).measure.map Sum.inl)
      ((closedBallSpace Y.toPointedMeasured r).measure.map Sum.inr)
    rw [ballSumMap_left_measure,ballSumMap_right_measure] at hp
    have hp' := ENNReal.toReal_mono (show ENNReal.ofReal δ + Y.measure (radialShell Y.root r δ) ≠ ∞ by finiteness) (hp.trans hrestricted)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hδ.le] at hp'
    change dist (Sum.inl (closedBallSpace X.toPointedMeasured r).root)
      (Sum.inr (closedBallSpace Y.toPointedMeasured r).root) + _ ≤ _
    have hr' : dist (Sum.inl (closedBallSpace X.toPointedMeasured r).root)
        (Sum.inr (closedBallSpace Y.toPointedMeasured r).root) ≤ δ := hroot
    change levyProkhorovDist _ _ ≤ _ at hp'
    linarith
  have hbdd : BddBelow {d : ℝ | ∃ m', CompatibleSumMetric (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) m' ∧ d = commonAmbientGPCost _ _ m'} := by
    refine ⟨0,?_⟩
    rintro d ⟨m',_,rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  exact (csInf_le hbdd ⟨mb,hb,rfl⟩).trans hcostball

theorem compactGP_ball_le_of_compactGP_lt (X Y : ProperPointedMeasured)
    [IsFiniteMeasure X.measure] [IsFiniteMeasure Y.measure] (r : ℝ≥0) (δ : ℝ) (hδ : 0<δ)
    (hcost : compactGP X.toPointedMeasured Y.toPointedMeasured < δ) :
    compactGP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) ≤
      2*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
  have hNonempty : {d : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        d = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m}.Nonempty := by
    exact ⟨_,Metric.metricSpaceSum,⟨Metric.isometry_inl,Metric.isometry_inr⟩,rfl⟩
  have hBounded : BddBelow {d : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        d = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m} := by
    refine ⟨0,?_⟩
    rintro d ⟨m,_,rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  obtain ⟨_,⟨m,hm,rfl⟩,hClose⟩ := (csInf_lt_iff hBounded hNonempty).mp hcost
  exact compactGP_ball_le_common_cost X Y m hm r δ hδ hClose

end WP.V5.MeasuredGeometry.CompactBallRestriction
