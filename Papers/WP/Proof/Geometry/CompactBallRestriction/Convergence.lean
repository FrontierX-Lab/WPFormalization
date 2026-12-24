import Papers.WP.Proof.Geometry.CompactBallRestriction.Cost
import Papers.WP.Proof.Geometry.CompactBallRestriction.ShellLimit

/-! OWN compact-ball restriction continuity, for arbitrary compact prelimits
and a radially geodesic limiting ambient metric with a null limiting sphere. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

theorem compactGHP_nonneg_any (A B : PointedMeasured) : 0 ≤ compactGHP A B := by
  apply le_csInf
  · exact ⟨_,Metric.metricSpaceSum,⟨Metric.isometry_inl,Metric.isometry_inr⟩,rfl⟩
  · rintro d ⟨m,_,rfl⟩
    dsimp only [commonAmbientGHPCost,levyProkhorovDist]
    exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg

theorem exists_ball_restriction_modulus (Y : CompactPointedMeasured)
    (r : ℝ≥0) (hr : 0 < r) (hgeo : RootGeodesic Y.toPointedMeasured)
    (hnull : NullRadialBoundary Y.toPointedMeasured r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : CompactPointedMeasured,
      compactGHP X.toPointedMeasured Y.toPointedMeasured < δ →
      compactGHP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) < ε := by
  have hs : Tendsto (fun δ : ℝ => (Y.measure (radialShell Y.root r δ)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (radialShell_mass_tendsto_zero Y.measure Y.root r hnull)
  have ht : Tendsto (fun δ : ℝ => 5*δ + (Y.measure (radialShell Y.root r δ)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have h5 : Tendsto (fun δ : ℝ => 5*δ) (𝓝[>] 0) (𝓝 (5*0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_add] using h5.add hs
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hr' : 0 < (r : ℝ)/2 := by exact half_pos (show 0 < (r : ℝ) from hr)
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < (r : ℝ)/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr')
  obtain ⟨δ,hδ,hsmall,hbound⟩ := (hp.and (hm.and (ht.eventually (Iio_mem_nhds hε)))).exists
  refine ⟨δ,hδ,?_⟩
  intro X hX
  obtain ⟨_,⟨m,hm,rfl⟩,hcost⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp hX
  exact (compactGHP_ball_le_common_cost X Y m hm hgeo r δ hδ (by linarith) hcost).trans_lt hbound

theorem compact_ball_restriction_rooted (Xn : ℕ → CompactPointedMeasured)
    (X : CompactPointedMeasured) (r : ℝ≥0) (hr : 0 < r)
    (hX : RootGeodesic X.toPointedMeasured)
    (hboundary : NullRadialBoundary X.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0)) :
    Tendsto (fun n => compactGHP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (compactGHP_nonneg_any _ _))
  · intro ε hε
    obtain ⟨δ,hδ,hm⟩ := exists_ball_restriction_modulus X r hr hX hboundary ε hε
    filter_upwards [hconv.eventually (Iio_mem_nhds hδ)] with n hn
    exact hm (Xn n) hn

/-- Literal original complete target; no geodesicity is added to prelimits. -/
theorem compact_ball_restriction_proved (Xn : ℕ → CompactPointedMeasured)
    (X : CompactPointedMeasured) (r : ℝ≥0) (hr : 0 < r)
    (hX : Geodesic X.toPointedMeasured)
    (hboundary : NullRadialBoundary X.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0)) :
    Tendsto (fun n => compactGHP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0) :=
  compact_ball_restriction_rooted Xn X r hr
    (geodesic_implies_rootGeodesic X.toPointedMeasured hX) hboundary hconv

end WP.V5.MeasuredGeometry.CompactBallRestriction
