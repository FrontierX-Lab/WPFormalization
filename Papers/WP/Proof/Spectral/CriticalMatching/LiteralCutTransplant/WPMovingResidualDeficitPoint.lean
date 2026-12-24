import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingDeficitPoint
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.CompactStats

/-! Residual and cuspidal parts of the actual moving deficit measure on the
original positive deficit carrier, with exact multiplicity and upper tails. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.HeckeScalarProof WP.V5.Stage1.CriticalSplit
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

private theorem movingDeficit_map_measurable (c : ℝ) (hc : 0 < c) :
    Measurable (movingDeficitOfEnergy c hc) := by
  apply Continuous.measurable
  exact ((continuous_const.sub continuous_subtype_val).div_const _).subtype_mk _

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)

/-- Moving deficit pushforward of the residual part of the same source. -/
def movingSourceResidualDeficitPoint (g n : ℕ) : G.Moduli g n (fun _=>0) → PointMeasure EdgeDeficit :=
  if hc : 0 < cuspScale g n then
    movingDeficitPushforward (cuspScale g n) hc ∘ actualResidualPoint W hG Q g n
  else fun _=>emptyPointMeasure

/-- Moving deficit pushforward of the cuspidal part of the same source. -/
def movingSourceCuspidalDeficitPoint (g n : ℕ) : G.Moduli g n (fun _=>0) → PointMeasure EdgeDeficit :=
  if hc : 0 < cuspScale g n then
    movingDeficitPushforward (cuspScale g n) hc ∘ actualCuspidalPoint W hG Q g n
  else fun _=>emptyPointMeasure

theorem movingSourceResidualDeficitPoint_measurable (g n : ℕ) :
    Measurable (movingSourceResidualDeficitPoint hG Q g n) := by
  by_cases hc : 0 < cuspScale g n
  · simpa only [movingSourceResidualDeficitPoint,dite_eq_left hc] using
      (movingDeficitPushforward_measurable (cuspScale g n) hc).comp
        (actualResidualPoint_measurable W hG Q g n)
  · simpa only [movingSourceResidualDeficitPoint,dite_eq_right hc] using
      (measurable_const : Measurable (fun _ : G.Moduli g n (fun _=>0)=>emptyPointMeasure (E:=EdgeDeficit)))

theorem movingSourceCuspidalDeficitPoint_measurable (g n : ℕ) :
    Measurable (movingSourceCuspidalDeficitPoint hG Q g n) := by
  by_cases hc : 0 < cuspScale g n
  · simpa only [movingSourceCuspidalDeficitPoint,dite_eq_left hc] using
      (movingDeficitPushforward_measurable (cuspScale g n) hc).comp
        (actualCuspidalPoint_measurable W hG Q g n)
  · simpa only [movingSourceCuspidalDeficitPoint,dite_eq_right hc] using
      (measurable_const : Measurable (fun _ : G.Moduli g n (fun _=>0)=>emptyPointMeasure (E:=EdgeDeficit)))

theorem movingSourceDeficitPoint_measure_split (g n : ℕ) (X : G.Moduli g n (fun _=>0)) :
    (movingSourceDeficitPoint hG Q g n X).toMeasure =
      (movingSourceResidualDeficitPoint hG Q g n X).toMeasure +
      (movingSourceCuspidalDeficitPoint hG Q g n X).toMeasure := by
  by_cases hc : 0 < cuspScale g n
  · simp only [movingSourceDeficitPoint,movingSourceResidualDeficitPoint,
      movingSourceCuspidalDeficitPoint,dite_eq_left hc,Function.comp_apply,movingDeficitPushforward]
    rw [actual_source_measure_split W hG Q g n X,Measure.map_add _ _ (movingDeficit_map_measurable _ hc)]
  · simp [movingSourceDeficitPoint,movingSourceResidualDeficitPoint,
      movingSourceCuspidalDeficitPoint,dite_eq_right hc,emptyPointMeasure]

theorem movingSourceCuspidalDeficitPoint_upper_tail (g n : ℕ) (hc : 0 < cuspScale g n)
    (a : ℝ) (ha : 0<a) (X : G.Moduli g n (fun _=>0)) :
    (movingSourceCuspidalDeficitPoint hG Q g n X).toMeasure {x : EdgeDeficit | a ≤ x.val} =
      sourceCuspWindow W hG g n (1/4-a*(cuspScale g n)^2) X := by
  let c := cuspScale g n
  have ht : 1/4-a*c^2<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hc))
  simp only [movingSourceCuspidalDeficitPoint,dite_eq_left hc,Function.comp_apply,movingDeficitPushforward]
  rw [Measure.map_apply (movingDeficit_map_measurable _ hc) (measurableSet_le measurable_const measurable_subtype_coe),
    ←actualCuspidalPoint_prefix W hG Q g n _ ht X,←PointMeasure.count_spec]
  congr 1
  ext e
  simp only [mem_preimage,mem_ofPred_eq,movingDeficitOfEnergy,le_div_iff₀ (sq_pos_of_pos hc)]
  change a*c^2≤1/4-e.val ↔ e.val≤1/4-a*c^2
  constructor <;> intro h <;> linarith

end WP.V5.Stage1.LiteralCutTransplant
