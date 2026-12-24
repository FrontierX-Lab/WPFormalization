import Papers.WP.Proof.Geometry.CompactProperContinuity.Restriction

/-! Approximate midpoints at a safely interior pair pass to a compact
GHP limit of large closed balls of proper length spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

/-- The midpoint of an interior pair remains in the selected inner ball.
All distances are the ambient distances of the original pointed spaces. -/
theorem exists_interior_approximate_midpoint_of_ball_limit
    (X : ℕ → ProperPointedMeasured) (hX : ∀ n, ApproximateMidpoints (X n).toPointedMeasured)
    (Y : CompactPointedMeasured) (R r : ℝ≥0) (hr : r ≤ R)
    (hY : Tendsto (fun n => compactGHP ((X n).closedBall R).toPointedMeasured Y.toPointedMeasured)
      atTop (𝓝 0))
    (x y : Y) (hRoom : 2 * (dist x Y.root + dist y Y.root) + 2 < (r : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : Y, z ∈ closedBall Y.root (r : ℝ) ∧
      |2 * dist x z - dist x y| + |2 * dist y z - dist x y| ≤ ε := by
  let δ := min (1 / 100 : ℝ) (ε / 100)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 100 := min_le_left _ _
  have hδε : δ ≤ ε / 100 := min_le_right _ _
  obtain ⟨n, hn⟩ := (hY.eventually (gt_mem_nhds hδ)).exists
  let A := (X n).closedBall R
  change compactGHP A.toPointedMeasured Y.toPointedMeasured < δ at hn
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
  obtain ⟨_, ⟨x', rfl⟩, hx⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self x) hH hFin
  obtain ⟨_, ⟨y', rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hH hFin
  have hDist (a b : Y) (a' b' : A) (ha : dist (u a) (l a') < δ)
      (hb : dist (u b) (l b') < δ) : |dist a b - dist a' b'| ≤ 2 * δ := by
    have h := dist_dist_dist_le (u a) (u b) (l a') (l b')
    rw [Real.dist_eq, hu.dist_eq, hl.dist_eq] at h
    linarith
  have hx' : dist (u x) (l x') < δ := by simpa only [dist_comm] using hx
  have hy' : dist (u y) (l y') < δ := by simpa only [dist_comm] using hy
  have hxy := hDist x y x' y' hx' hy'
  have hrootx := hDist x Y.root x' A.root hx' hRoot
  obtain ⟨z', hz'⟩ := hX n x'.val y'.val δ hδ
  have hZBound : dist z' (X n).root ≤ 2 * (dist x Y.root + dist y Y.root) + 1 := by
    have hStep := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hz')).2
    have hXRoot := (abs_le.mp hrootx).1
    have hPreDistance := (abs_le.mp hxy).1
    have hZTriangle := dist_triangle z' x'.val (X n).root
    rw [dist_comm z' x'.val] at hZTriangle
    have hXYTriangle := dist_triangle x Y.root y
    rw [dist_comm Y.root y] at hXYTriangle
    change - (2 * δ) ≤ dist x Y.root - dist x'.val (X n).root at hXRoot
    change - (2 * δ) ≤ dist x y - dist x'.val y'.val at hPreDistance
    linarith [dist_nonneg (x := x) (y := Y.root), dist_nonneg (x := y) (y := Y.root)]
  have hOuter : dist z' (X n).root ≤ (R : ℝ) :=
    hZBound.trans ((show 2 * (dist x Y.root + dist y Y.root) + 1 ≤ (r : ℝ) by linarith).trans
      (by exact_mod_cast hr))
  let zA : A := ⟨z', hOuter⟩
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    exists_dist_lt_of_hausdorffDist_lt (mem_range_self zA) hH hFin
  have hz₀ : dist (u z) (l zA) < δ := by simpa only [dist_comm] using hz
  have hZRoot := (abs_le.mp (hDist z Y.root zA A.root hz₀ hRoot)).2
  change dist z Y.root - dist z' (X n).root ≤ 2 * δ at hZRoot
  refine ⟨z, ?_, ?_⟩
  · change dist z Y.root ≤ (r : ℝ)
    linarith
  · have hXZ := abs_le.mp (hDist x z x' zA hx' hz₀)
    have hYZ := abs_le.mp (hDist y z y' zA hy' hz₀)
    have hXY := abs_le.mp hxy
    have hPreX : |2 * dist x' zA - dist x' y'| ≤ δ :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hz'
    have hPreY : |2 * dist y' zA - dist x' y'| ≤ δ :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hz'
    have ha := abs_le.mp hPreX
    have hb := abs_le.mp hPreY
    have hxB : |2 * dist x z - dist x y| ≤ 7 * δ := by
      rw [abs_le]
      constructor <;> linarith [hXZ.1, hXZ.2, hXY.1, hXY.2, ha.1, ha.2]
    have hyB : |2 * dist y z - dist x y| ≤ 7 * δ := by
      rw [abs_le]
      constructor <;> linarith [hYZ.1, hYZ.2, hXY.1, hXY.2, hb.1, hb.2]
    linarith

end WP.V5.MeasuredGeometry.PolishConstruction
