import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Critical.ModelCountUI.Prefix

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ActualPointProcessMatching
open WP.Probability WP.V5.Stage1.SharpCountMatching
open MeasureTheory Filter Set
open scoped _root_.Topology NNReal ENNReal

lemma prefix_count_real (S:ℝ≥0)(ξ:PointMeasure ℝ≥0) :
    (ξ.count ℝ≥0 (nnrealPrefixWindow S):ℝ)=ModelCountUI.prefixReal S ξ := by
  rw [←ENNReal.toReal_natCast,←PointMeasure.count_spec]
  rfl

/-- Integer rigidity upgrades the already proved REAL vague-prefix
continuity to genuine Nat counts. No count law or atom assumption is added
beyond the exact ordinary continuity-point condition. -/
lemma prefix_count_continuousAt (S:ℝ≥0)(ξ:PointMeasure ℝ≥0)
    (hξ:ξ.toMeasure {S}=0) :
    ContinuousAt (fun η:PointMeasure ℝ≥0=>η.count ℝ≥0 (nnrealPrefixWindow S)) ξ := by
  have he:(fun η:PointMeasure ℝ≥0=>(η.count ℝ≥0 (nnrealPrefixWindow S):ℝ))=
      ModelCountUI.prefixReal S:=funext (prefix_count_real S)
  have hc:ContinuousAt (fun η:PointMeasure ℝ≥0=>(η.count ℝ≥0 (nnrealPrefixWindow S):ℝ)) ξ:=by
    rw [he]
    exact ModelCountUI.prefixReal_continuousAt S ξ hξ
  apply (show ContinuousAt (fun _:PointMeasure ℝ≥0=>ξ.count ℝ≥0 (nnrealPrefixWindow S)) ξ from continuousAt_const).congr_of_eventuallyEq
  have hn:=hc.eventually (Metric.ball_mem_nhds
    (ξ.count ℝ≥0 (nnrealPrefixWindow S):ℝ) zero_lt_one)
  filter_upwards [hn] with η hη
  by_contra hne
  have hb:=nat_ne_implies_one_le_abs_sub (η.count ℝ≥0 (nnrealPrefixWindow S))
    (ξ.count ℝ≥0 (nnrealPrefixWindow S)) hne
  exact (not_lt_of_ge hb) (by simpa only [Metric.mem_ball,Real.dist_eq] using hη)

lemma finite_prefix_counts_continuousAt {d:ℕ}(S:Fin d→ℝ≥0)(ξ:PointMeasure ℝ≥0)
    (hξ:∀i,ξ.toMeasure {S i}=0) :
    ContinuousAt (fun η:PointMeasure ℝ≥0=>fun i=>η.count ℝ≥0 (nnrealPrefixWindow (S i))) ξ :=
  continuousAt_pi.2 (fun i=>prefix_count_continuousAt (S i) ξ (hξ i))

end WP.V5.Stage1.ActualPointProcessMatching
