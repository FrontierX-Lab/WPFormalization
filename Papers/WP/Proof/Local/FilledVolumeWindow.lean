import Papers.WP.Proof.Geometry.MeasuredGHPPolish.LimitMidpoints
import Papers.WP.Proof.Geometry.CompactGHPQuotient
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! A uniform area estimate for compact balls observed in the filled limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
open WP.V5.MeasuredGeometry

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet

def smallVolumeWindow (δ : ℝ) : Set CompactGHP :=
  closure {v | ∃ A : CompactPointedMeasured, toCompactGHP A = v ∧
    ∀ x : A, A.measure (ball x (5 * δ)) ≤ ENNReal.ofReal (6 * (5 * δ) ^ 2)}

theorem smallVolumeWindow_measurable (δ : ℝ) : MeasurableSet (smallVolumeWindow δ) :=
  isClosed_closure.measurableSet

theorem volumeWindow_of_finite (X : ProperPointedMeasured) (r : ℝ≥0) (δ : ℝ)
    (h : ∀ x : X, X.measure (ball x (5 * δ)) ≤ ENNReal.ofReal (6 * (5 * δ) ^ 2)) :
    compactBallGHP X r ∈ smallVolumeWindow δ := by
  refine subset_closure ⟨X.closedBall r,rfl,?_⟩
  intro x
  change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X))
    (ball x (5 * δ)) ≤ _
  rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  refine (measure_mono ?_).trans (h x.val)
  rintro _ ⟨y,hy,rfl⟩
  exact hy

/-- A closed approximation to the volume test suffices. The radius margin
absorbs the costs of moving the center and thickening the ball. -/
theorem volumeWindow_bound (Y : CompactPointedMeasured) {δ : ℝ} (hδ : 0 < δ)
    (hy : toCompactGHP Y ∈ smallVolumeWindow δ) (x : Y) :
    Y.measure (ball x (2 * δ)) ≤ ENNReal.ofReal (6 * (5 * δ) ^ 2) + ENNReal.ofReal δ := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  unfold smallVolumeWindow at hy
  obtain ⟨v,⟨A,rfl,ha⟩,hv⟩ := Metric.mem_closure_iff.mp hy δ hδ
  rw [dist_comm] at hv
  have hdist : compactGHPDistance (toCompactGHP A) (toCompactGHP Y) =
      compactGHP A.toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq A Y
  have hn : compactGHP A.toPointedMeasured Y.toPointedMeasured < δ := hdist ▸ hv
  obtain ⟨_, ⟨m, hm, rfl⟩, hCost⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow A Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty A Y)).mp hn
  let : MetricSpace (A ⊕ Y) := m
  let : TopologicalSpace (A ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (A ⊕ Y) :=
    RadialClass.originalSumBorel A.toPointedMeasured Y.toPointedMeasured
  let l : A → A ⊕ Y := Sum.inl
  let u : Y → A ⊕ Y := Sum.inr
  obtain ⟨hl, hu⟩ := hm
  change Isometry l at hl
  change Isometry u at hu
  change dist (l A.root) (u Y.root) + hausdorffDist (range l) (range u) +
    levyProkhorovDist (A.measure.map l) (Y.measure.map u) < δ at hCost
  have hLP : 0 ≤ levyProkhorovDist (A.measure.map l) (Y.measure.map u) := ENNReal.toReal_nonneg
  have hRoot : dist (u Y.root) (l A.root) < δ := by
    rw [dist_comm]
    linarith [hausdorffDist_nonneg (s := range l) (t := range u)]
  have hH : hausdorffDist (range l) (range u) < δ := by
    linarith [dist_nonneg (x := l A.root) (y := u Y.root)]
  have hFin : hausdorffEDist (range l) (range u) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, A.root, rfl⟩ ⟨_, Y.root, rfl⟩
      (isCompact_range hl.continuous).isBounded (isCompact_range hu.continuous).isBounded
  obtain ⟨_, ⟨a,rfl⟩, ha'⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self x) hH hFin
  have hL : levyProkhorovEDist (A.measure.map l) (Y.measure.map u) < ENNReal.ofReal δ := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hδ.le]
    change levyProkhorovDist (A.measure.map l) (Y.measure.map u) < δ
    linarith [dist_nonneg (x := l A.root) (y := u Y.root),
      hausdorffDist_nonneg (s := range l) (t := range u)]
  have ho (S : Set (A ⊕ Y)) (hS : IsOpen S) : MeasurableSet S :=
    RadialClass.originalSumBorel_of_open_preimages A.toPointedMeasured Y.toPointedMeasured S
      (hS.preimage hl.continuous) (hS.preimage hu.continuous)
  have hm₁ : Measurable l := RadialClass.originalSumBorel_inl_measurable _ _
  have hm₂ : Measurable u := RadialClass.originalSumBorel_inr_measurable _ _
  have hh := right_measure_le_of_levyProkhorovEDist_lt hL
    (ho (ball (u x) (2 * δ)) isOpen_ball)
  rw [ENNReal.toReal_ofReal hδ.le, Measure.map_apply hm₂
    (ho _ isOpen_ball), Measure.map_apply hm₁
    (ho _ isOpen_thickening)] at hh
  refine le_trans (measure_mono ?_) (hh.trans (add_le_add ((measure_mono ?_).trans (ha a)) le_rfl))
  · intro y hy
    change dist (u y) (u x) < _
    rw [hu.dist_eq]
    exact hy
  · intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hy
    change dist y a < _
    rw [← hl.dist_eq]
    have hx := mem_ball.mp hz
    have hr := dist_triangle (l y) z (u x)
    have hr' := dist_triangle (l y) (u x) (l a)
    rw [dist_comm (l a) (u x)] at ha'
    linarith

end WP.V5.Spectral.PlanarCutoffs.SphereNet
