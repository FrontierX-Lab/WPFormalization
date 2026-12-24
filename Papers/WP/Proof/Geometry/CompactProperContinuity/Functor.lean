import Papers.WP.Proof.Geometry.CompactProperContinuity.Restriction
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Papers.WP.Proof.Geometry.CompactProperEndpoint.QuotientMap
import Papers.WP.Proof.Geometry.ProperBallDominatedConvergence
import Papers.WP.Proof.Geometry.ProperMeasuredGluing.GHPMetric
import Mathlib.Topology.Sequences

/-! ALL-compact forward continuity of the literal compact-to-proper quotient
map. No prelimit/limit length, geodesic or incoming null-sphere condition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.MeasuredGeometry.CompactProper

theorem compact_toProper_localGHP_tendsto (Xn : ℕ → CompactPointedMeasured)
    (X : CompactPointedMeasured)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0)) :
    Tendsto (fun n => localGHP (Xn n).toProper X.toProper) atTop (𝓝 0) := by
  have hg : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      r ∉ localMinimumValues (fun x : X => dist x X.root) := by
    apply ae_iff.mpr
    simpa only [localMinimumValues,mem_ofPred_eq,not_not] using (localMinimumValues_countable (fun x : X => dist x X.root)).measure_zero
      (volume.restrict (Ioi (0 : ℝ)))
  have hc : {r : ℝ | X.measure (sphere X.root r) ≠ 0}.Countable := by
    have h := Measure.countable_meas_level_set_pos (μ:=X.measure)
      (g:=fun x : X => dist x X.root) (by fun_prop)
    simpa only [ne_eq,←pos_iff_ne_zero,sphere] using h
  have hn : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), X.measure (sphere X.root r)=0 :=
    ae_iff.mpr (hc.measure_zero _)
  apply ProperCosts.ball_ghp_integral_tendsto_zero (fun n => (Xn n).toProper) X.toProper
  filter_upwards [hg,hn,ae_restrict_mem measurableSet_Ioi] with r hr hnull hpos
  have hr' : 0 < r.toNNReal := Real.toNNReal_pos.mpr hpos
  have hcoe : (r.toNNReal : ℝ)=r := Real.coe_toNNReal r hpos.le
  apply compact_ball_restriction_of_inward_density Xn X r.toNNReal hr'
  · simpa only [hcoe] using
      closedBall_subset_closure_ball_of_not_localMinimumValue X.root r hr
  · simpa only [NullRadialBoundary,hcoe] using hnull
  · exact hconv

@[instance_reducible] def properClassMetric : MetricSpace ProperGHP :=
  let h := ProperGluing.localGHP_metric_axioms_proved
  let hs : ∀ x, localGHPDistance x x=0 := fun x => (h.2.2.2 x x).mpr rfl
  let hz : ∀ x y, localGHPDistance x y=0 → x=y := fun x y => (h.2.2.2 x y).mp
  @MetricSpace.replaceTopology ProperGHP inferInstance
    (distanceMetric localGHPDistance hs h.2.1 h.2.2.1 hz)
    (distanceMetric_topology localGHPDistance hs h.2.1 h.2.2.1 hz)

theorem continuous_compactToProperClass : Continuous compactToProperClass := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  let _ : MetricSpace ProperGHP := properClassMetric
  apply SeqContinuous.continuous
  intro u x hu
  choose Xn hXn using (fun n => Quot.exists_rep (u n))
  obtain ⟨X,hX⟩ := Quot.exists_rep x
  have hd := (tendsto_iff_dist_tendsto_zero).mp hu
  have heq : (fun n => dist (u n) x) =
      (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured) := by
    funext n
    change compactGHPDistance (u n) x = _
    rw [←hXn n,←hX]
    exact CompactGHPQuotient.representative_inf_eq (Xn n) X
  rw [heq] at hd
  have ht := compact_toProper_localGHP_tendsto Xn X hd
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have heq' : (fun n => dist (compactToProperClass (u n)) (compactToProperClass x)) =
      (fun n => localGHP (Xn n).toProper X.toProper) := by
    funext n
    change localGHPDistance (compactToProperClass (u n)) (compactToProperClass x) = _
    rw [←hXn n,←hX]
    exact ProperZero.properGHP_representative_inf_eq (Xn n).toProper X.toProper
  change Tendsto (fun n => dist (compactToProperClass (u n)) (compactToProperClass x)) atTop (𝓝 0)
  rw [heq']
  exact ht

theorem measurable_compactToProperClass : Measurable compactToProperClass :=
  continuous_compactToProperClass.measurable

theorem continuous_local_test_compactToProperClass (G : ProperGHP → ℝ)
    (hG : ∀ x y, |G x-G y| ≤ localGHPDistance x y) :
    Continuous (fun x : CompactGHP => G (compactToProperClass x)) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  have hl : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |G x-G y| ≤ (1 : ℝ)*localGHPDistance x y
    simpa only [one_mul] using hG x y
  exact hl.continuous.comp continuous_compactToProperClass

end WP.V5.MeasuredGeometry.CompactGlobal
