import Papers.WP.Proof.Geometry.CompactBallRestriction.SmallSum
import Papers.WP.Proof.Geometry.CompactBallRestriction.BallHausdorff
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison

/-! A quantitative estimate on the literal infimum defining compactGHP of
ambient closed balls, with the original finite measure and sum convention. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

theorem compactGHP_ball_le_common_cost (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (hgeo : RootGeodesic Y.toPointedMeasured) (r : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hr : 2*δ ≤ r)
    (hcost : commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m < δ) :
    compactGHP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) ≤
      5*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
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
    have hH := hausdorffDist_nonneg (s := range (Sum.inl : X → X ⊕ Y)) (t := range (Sum.inr : Y → X ⊕ Y))
    have hL : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + _ + levyProkhorovDist μ ν < δ at hcost
    linarith
  have hH : hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) < δ := by
    have hL : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
    have hR : 0 ≤ dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) := dist_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + _ + levyProkhorovDist μ ν < δ at hcost
    linarith
  have hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
    have hH0 := hausdorffDist_nonneg (s := range (Sum.inl : X → X ⊕ Y)) (t := range (Sum.inr : Y → X ⊕ Y))
    have hR : 0 ≤ dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) := dist_nonneg
    change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + _ + levyProkhorovDist μ ν < δ at hcost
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
  have hballH := root_closedBall_images_hausdorff_le X Y m ⟨iX,iY⟩ hgeo r δ hδ hr hroot hH
  have hcostball : commonAmbientGHPCost (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) mb ≤ 5*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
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
    have hfm : MeasurableEmbedding f := ballSumMap_measurableEmbedding X Y r
    have hp := levyProkhorovEDist_le_map_isometry f hf hfm
      ((closedBallSpace X.toPointedMeasured r).measure.map Sum.inl)
      ((closedBallSpace Y.toPointedMeasured r).measure.map Sum.inr)
    rw [ballSumMap_left_measure,ballSumMap_right_measure] at hp
    have hp' := ENNReal.toReal_mono (show ENNReal.ofReal δ + Y.measure (radialShell Y.root r δ) ≠ ∞ by finiteness) (hp.trans hrestricted)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hδ.le] at hp'
    have hh : hausdorffDist (range (Sum.inl : closedBallSpace X.toPointedMeasured r → _))
        (range (Sum.inr : closedBallSpace Y.toPointedMeasured r → _)) ≤ 3*δ := by
      rw [←Metric.hausdorffDist_image hf]
      have hl : f '' range (Sum.inl : closedBallSpace X.toPointedMeasured r → _) =
          Sum.inl '' closedBall X.root (r : ℝ) := by
        ext p
        constructor
        · rintro ⟨_,⟨x,rfl⟩,rfl⟩
          exact ⟨x.val,x.property,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨Sum.inl ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
      have hr : f '' range (Sum.inr : closedBallSpace Y.toPointedMeasured r → _) =
          Sum.inr '' closedBall Y.root (r : ℝ) := by
        ext p
        constructor
        · rintro ⟨_,⟨y,rfl⟩,rfl⟩
          exact ⟨y.val,y.property,rfl⟩
        · rintro ⟨y,hy,rfl⟩
          exact ⟨Sum.inr ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,rfl⟩
      rw [hl,hr]
      exact hballH
    change dist (Sum.inl (closedBallSpace X.toPointedMeasured r).root)
      (Sum.inr (closedBallSpace Y.toPointedMeasured r).root) + _ + _ ≤ _
    have hr' : dist (Sum.inl (closedBallSpace X.toPointedMeasured r).root)
        (Sum.inr (closedBallSpace Y.toPointedMeasured r).root) ≤ δ := hroot
    change levyProkhorovDist _ _ ≤ _ at hp'
    linarith
  have hbdd : BddBelow {d : ℝ | ∃ m', CompatibleSumMetric (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) m' ∧ d = commonAmbientGHPCost _ _ m'} := by
    refine ⟨0,?_⟩
    rintro d ⟨m',_,rfl⟩
    dsimp only [commonAmbientGHPCost,levyProkhorovDist]
    exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg
  exact (csInf_le hbdd ⟨mb,hb,rfl⟩).trans hcostball

end WP.V5.MeasuredGeometry.CompactBallRestriction
