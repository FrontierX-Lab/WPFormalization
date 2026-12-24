import Papers.WP.Proof.Geometry.CompactGHPMetric.RadialCost

/-! The ordinary right-continuity of the original compact rooted GHP
cost between nested ambient balls of one proper measured space. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace WP.V5.MeasuredGeometry.Classical

/-- Actual closed balls of the SAME proper space, with restricted ambient
distance and unscaled restricted measure. Radius zero is included. -/
theorem proper_closed_ball_self_ghp_right_continuous
    (X : ProperPointedMeasured) (r : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => compactGHP
      (closedBallSpace X.toPointedMeasured s)
      (closedBallSpace X.toPointedMeasured r)) (Ici r) r := by
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  obtain ⟨t,ht,hNear⟩ := exists_closedBall_subset_thickening X (r : ℝ) a ha
  obtain ⟨u,hu,hMass⟩ := exists_closedBall_shell_mass_lt X (r : ℝ) (ENNReal.ofReal_pos.mpr ha)
  let d := min (t - (r : ℝ)) (u - (r : ℝ))
  have hd : 0 < d := lt_min (sub_pos.mpr ht) (sub_pos.mpr hu)
  refine ⟨d,hd,?_⟩
  intro s hs hsr
  change r ≤ s at hs
  rw [NNReal.dist_eq] at hsr
  have hsReal : (s : ℝ) - r < d := (abs_lt.mp hsr).2
  have hst : (s : ℝ) ≤ t := by
    have h := hsReal.trans_le (min_le_left (t - (r : ℝ)) (u - (r : ℝ)))
    linarith
  have hsu : (s : ℝ) ≤ u := by
    have h := hsReal.trans_le (min_le_right (t - (r : ℝ)) (u - (r : ℝ)))
    linarith
  have hBall : ∀ x ∈ closedBall X.root (s : ℝ), ∃ y ∈ closedBall X.root (r : ℝ), dist x y ≤ a := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (hNear (closedBall_subset_closedBall hst hx))
    exact ⟨y,hy,hxy.le⟩
  have hBound := compact_ghp_nested_closedBall_le X hs a ha.le hBall
  have hM : X.measure (closedBall X.root (s : ℝ) \ closedBall X.root (r : ℝ)) < ENNReal.ofReal a :=
    (measure_mono (sdiff_subset_sdiff_left (closedBall_subset_closedBall hsu))).trans_lt hMass
  have hRealMass := (ENNReal.toReal_lt_toReal (ne_top_of_lt hM) ENNReal.ofReal_ne_top).mpr hM
  rw [ENNReal.toReal_ofReal ha.le] at hRealMass
  have hZero : compactGHP (X.closedBall r).toPointedMeasured (X.closedBall r).toPointedMeasured = 0 :=
    compact_ghp_zero_of_rooted_measured_isometry _ _ ⟨IsometryEquiv.refl _,rfl,Measure.map_id⟩
  change dist (compactGHP (X.closedBall s).toPointedMeasured (X.closedBall r).toPointedMeasured)
    (compactGHP (X.closedBall r).toPointedMeasured (X.closedBall r).toPointedMeasured) < ε
  rw [Real.dist_eq, hZero, sub_zero, abs_of_nonneg (compact_ghp_nonneg _ _)]
  dsimp [a] at hRealMass hBound
  exact hBound.trans_lt (by linarith)

end WP.V5.MeasuredGeometry.Classical
