import Papers.WP.Proof.Spectral.Supercritical.ActualRates.FiniteTypeScores
import Papers.WP.Proof.Probability.PointMeasureDilation
import Papers.WP.Proof.Probability.PointMeasureAddition
import Papers.WP.Proof.Probability.PointMeasureCountInterfaces
import Papers.WP.Proof.RandomGeometry.GeneralPlanarWindowPointCounts

/-! The genuine untruncated physical score process for Section 17. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w

namespace WP.V5.Stage1.SupercriticalPlanarScore

open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

/-- Each physical type has the ordinary marked-length normalization
multiplied by the same factor `s`, divided by the cap area index. -/
def singleTypeScorePoint (X : G.Moduli g n (fun _ => 0)) (s : PositiveScale) (k : ℕ) :
    PointMeasure ℝ≥0 :=
  pointMeasureDilation ⟨s.val / ((k : ℝ≥0) + 1),div_pos s.property (by positivity)⟩
    (planarLengthPointMeasure H X (pantsLengthScale g n) (pantsLengthScale_pos g n) (k+2))

/-- Prefix of the type sum. A waist contributes once with its actual cusp
type and its exact original waist length. -/
def finiteTypeScorePoint (X : G.Moduli g n (fun _ => 0)) (s : PositiveScale) :
    ℕ → PointMeasure ℝ≥0
  | 0 => emptyPointMeasure
  | K+1 => pointMeasureAdd (finiteTypeScorePoint X s K) (singleTypeScorePoint H X s K)

/-- All possible original cusp types on the same surface. -/
def allTypeScorePoint (X : G.Moduli g n (fun _ => 0)) (s : PositiveScale) : PointMeasure ℝ≥0 :=
  finiteTypeScorePoint H X s (n-1)

private lemma count_add (ξ η : PointMeasure ℝ≥0) (B : RelCompactBorelWindow ℝ≥0) :
    (pointMeasureAdd ξ η).count ℝ≥0 B = ξ.count ℝ≥0 B + η.count ℝ≥0 B := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [Nat.cast_add,←PointMeasure.count_spec,←PointMeasure.count_spec,←PointMeasure.count_spec]
  exact Measure.add_apply _ _ _

private lemma score_dilation_Ioc (a : PositiveScale) (ξ : PointMeasure ℝ≥0) (x y : ℝ≥0) :
    (pointMeasureDilation a ξ).count ℝ≥0 (lengthIocWindow x y) =
      ξ.count ℝ≥0 (lengthIocWindow (x/a.val) (y/a.val)) := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [←PointMeasure.count_spec,←PointMeasure.count_spec,pointMeasureDilation_toMeasure]
  change (ξ.toMeasure.map (fun b => a.val*b)) (Ioc x y) = ξ.toMeasure (Ioc (x/a.val) (y/a.val))
  have hm : Measurable (fun b : ℝ≥0 => a.val*b) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm measurableSet_Ioc]
  congr 1
  ext b
  change (x<a.val*b ∧ a.val*b≤y) ↔ x/a.val<b ∧ b≤y/a.val
  rw [div_lt_iff₀ a.property,le_div_iff₀ a.property,mul_comm b a.val]

private lemma score_dilation_Iic (a : PositiveScale) (ξ : PointMeasure ℝ≥0) (y : ℝ≥0) :
    (pointMeasureDilation a ξ).count ℝ≥0 (nnrealPrefixWindow y) =
      ξ.count ℝ≥0 (nnrealPrefixWindow (y/a.val)) := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [←PointMeasure.count_spec,←PointMeasure.count_spec,pointMeasureDilation_toMeasure]
  change (ξ.toMeasure.map (fun b => a.val*b)) (Iic y) = ξ.toMeasure (Iic (y/a.val))
  have hm : Measurable (fun b : ℝ≥0 => a.val*b) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm measurableSet_Iic]
  congr 1
  ext b
  change a.val*b≤y ↔ b≤y/a.val
  rw [le_div_iff₀ a.property,mul_comm b a.val]

lemma finiteTypeScorePoint_Ioc (X : G.Moduli g n (fun _ => 0))
    (s : PositiveScale) (K : ℕ) (x y : ℝ≥0) :
    (finiteTypeScorePoint H X s K).count ℝ≥0 (lengthIocWindow x y) =
      ∑ k ∈ Finset.range K, (planarLengthPointMeasure H X (pantsLengthScale g n)
        (pantsLengthScale_pos g n) (k+2)).count ℝ≥0 (rescaledTypeWindow s.val x y k) := by
  induction K with
  | zero => simp [finiteTypeScorePoint,emptyPointMeasure_count]
  | succ k ih =>
    rw [finiteTypeScorePoint,count_add,ih,Finset.sum_range_succ,singleTypeScorePoint,score_dilation_Ioc]
    simp only [rescaledTypeWindow, div_div_eq_mul_div]

lemma finiteTypeScorePoint_prefix (X : G.Moduli g n (fun _ => 0))
    (s : PositiveScale) (K : ℕ) (t : ℝ≥0) :
    (finiteTypeScorePoint H X s K).count ℝ≥0 (nnrealPrefixWindow t) =
      ∑ k ∈ Finset.range K, H.planarCount X (k+2)
        ((t : ℝ)*((k : ℝ)+1) / ((s : ℝ≥0) : ℝ) / pantsLengthScale g n) := by
  induction K with
  | zero => simp [finiteTypeScorePoint,emptyPointMeasure_count]
  | succ k ih =>
    rw [finiteTypeScorePoint,count_add,ih,Finset.sum_range_succ,singleTypeScorePoint,
      score_dilation_Iic,planarLengthPointMeasure_prefix_count]
    simp only [NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,div_div_eq_mul_div]

lemma finiteTypeScorePoint_count_vector {d : ℕ} (X : G.Moduli g n (fun _ => 0))
    (s : PositiveScale) (K : ℕ) (lo hi : Fin d → ℝ≥0) :
    (fun i => (finiteTypeScorePoint H X s K).count ℝ≥0 (lengthIocWindow (lo i) (hi i))) =
      truncatedScoreCounts H K s.val lo hi X := by
  funext i
  rw [finiteTypeScorePoint_Ioc,truncatedScoreCounts]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

lemma finiteTypeScorePoint_aemeasurable (s : PositiveScale) (K : ℕ)
    (μ : Measure (G.Moduli g n (fun _ => 0))) :
    AEMeasurable (fun X => finiteTypeScorePoint H X s K) μ := by
  apply pointMeasure_nnreal_aemeasurable_of_prefix_counts_proved μ
  intro t
  simp_rw [finiteTypeScorePoint_prefix]
  exact (Finset.measurable_sum _ (fun _ _ => H.measurable_planarCount g n _ _)).aemeasurable

lemma finiteTypeScorePoint_zero (X : G.Moduli g n (fun _ => 0))
    (s : PositiveScale) (K : ℕ) : (finiteTypeScorePoint H X s K).toMeasure {0}=0 := by
  induction K with
  | zero => simp [finiteTypeScorePoint,emptyPointMeasure]
  | succ k ih =>
    rw [finiteTypeScorePoint,pointMeasureAdd_toMeasure,Measure.add_apply,ih,zero_add,
      singleTypeScorePoint,pointMeasureDilation_toMeasure]
    have hm : Measurable (fun x : ℝ≥0 => (s.val / ((k : ℝ≥0) + 1))*x) :=
      measurable_const.mul measurable_id
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    rw [show (fun x : ℝ≥0 => (s.val / ((k : ℝ≥0) + 1))*x) ⁻¹' {0}={0} by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mul_eq_zero,div_eq_zero_iff]
      simp [s.property.ne']]
    exact curveNNLengthMeasure_singleton_zero H X _ (pantsLengthScale_pos g n) _

/-- A common change of units acts on the full sum as one dilation, so a
varying saddle multiplier keeps every physical score atom. -/
theorem finiteTypeScorePoint_dilation (X : G.Moduli g n (fun _ => 0)) (s a : PositiveScale)
    (K : ℕ) :
    pointMeasureDilation a (finiteTypeScorePoint H X s K) =
      finiteTypeScorePoint H X ⟨a.val*s.val,mul_pos a.property s.property⟩ K := by
  have hm (b : ℝ≥0) : Measurable (fun x : ℝ≥0 => b*x) := measurable_const.mul measurable_id
  induction K with
  | zero =>
    apply pointMeasure_ext_toMeasure
    simp [finiteTypeScorePoint,emptyPointMeasure,pointMeasureDilation_toMeasure]
  | succ k ih =>
    have ih' := congrArg PointMeasure.toMeasure ih
    rw [pointMeasureDilation_toMeasure] at ih'
    apply pointMeasure_ext_toMeasure
    simp only [finiteTypeScorePoint,pointMeasureDilation_toMeasure,pointMeasureAdd_toMeasure,
      Measure.map_add _ _ (hm _),ih',singleTypeScorePoint,Measure.map_map (hm _) (hm _)]
    congr 2
    funext x
    simp only [Function.comp_apply]
    rw [←mul_assoc,mul_div_assoc]

end WP.V5.Stage1.SupercriticalPlanarScore
