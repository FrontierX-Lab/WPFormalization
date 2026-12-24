import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseQuarterRank
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeDenseConsequences
import Papers.WP.Proof.Probability.LawConvergenceBadEvent

/-! The ordinary quarter-capped positive eigenvalue vector under the dense point law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v w

namespace WP.V5.DenseGeometry

open WP.External WP.External.HyperbolicPacking WP.Probability WP.RandomGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.PruningScoreLawTransfer
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.DenseCapCount WP.V5.DenseShifts

private lemma dilated_orderedPoint_real (a : PositiveScale) (ξ : PointMeasure ℝ≥0)
    (k : ℕ) (hk : orderedPoint ξ k ≠ ∞) :
    (orderedPoint (pointMeasureDilation a ξ) k).toReal =
      (a.val : ℝ) * (orderedPoint ξ k).toReal := by
  let η := pointMeasureDilation a ξ
  have hh (t : ℝ≥0) :
      orderedPoint η k ≤ (t : ℝ≥0∞) ↔ orderedPoint ξ k ≤ ((t / a.val : ℝ≥0) : ℝ≥0∞) := by
    have hcount : η.count ℝ≥0 (nnrealPrefixWindow t) =
        ξ.count ℝ≥0 (nnrealPrefixWindow (t / a.val)) := by
      suffices h : (η.count ℝ≥0 (nnrealPrefixWindow t) : ℝ≥0∞) =
          (ξ.count ℝ≥0 (nnrealPrefixWindow (t / a.val)) : ℝ≥0∞) from by exact_mod_cast h
      rw [← η.count_spec ℝ≥0 (nnrealPrefixWindow t),
        ← ξ.count_spec ℝ≥0 (nnrealPrefixWindow (t / a.val))]
      change (pointMeasureDilation a ξ).toMeasure (Iic t) = ξ.toMeasure (Iic (t / a.val))
      rw [pointMeasureDilation_toMeasure, Measure.map_apply
        (show Measurable (fun x : ℝ≥0 => a.val * x) from measurable_const.mul measurable_id)
        measurableSet_Iic]
      congr 1
      ext x
      change a.val * x ≤ t ↔ x ≤ t / a.val
      rw [le_div_iff₀ a.property, mul_comm]
    rw [orderedPoint_le_iff, orderedPoint_le_iff, hcount]
  let x := (orderedPoint ξ k).toNNReal
  have hx : (x : ℝ≥0∞) = orderedPoint ξ k := ENNReal.coe_toNNReal hk
  have hu : orderedPoint η k ≤ ((a.val * x : ℝ≥0) : ℝ≥0∞) := by
    rw [hh, mul_div_cancel_left₀ _ a.property.ne', hx]
  let y := (orderedPoint η k).toNNReal
  have hy : (y : ℝ≥0∞) = orderedPoint η k :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hu)
  have hl : x ≤ y / a.val := ENNReal.coe_le_coe.mp (by rw [hx]; exact (hh y).mp hy.ge)
  have he : orderedPoint η k = ((a.val * x : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm hu ?_
    rw [← hy, ENNReal.coe_le_coe, mul_comm]
    exact (le_div_iff₀ a.property).mp hl
  change (orderedPoint η k).toReal = _
  rw [he, ENNReal.coe_toReal, NNReal.coe_mul, ← hx, ENNReal.coe_toReal]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG)

private lemma rank_present_of_finite {g n r : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (hA : 0 < supercriticalScale P g n)
    (hr : orderedPoint (sourceDenseSpectrumPointAg W hG Reg g n X) r ≠ ∞) :
    r < (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n)) := by
  let ξ := sourceDenseSpectrumPointAg W hG Reg g n X
  let t := (orderedPoint ξ r).toNNReal
  have ht : r < ξ.count ℝ≥0 (nnrealPrefixWindow t) :=
    (orderedPoint_le_iff ξ r t).mp (ENNReal.coe_toNNReal hr).ge
  apply ht.trans_le
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  suffices h : (ξ.count ℝ≥0 (nnrealPrefixWindow t) : ℝ≥0∞) ≤
      ((sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
        (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n)) : ℝ≥0∞) from by exact_mod_cast h
  rw [source_dense_positive_point_total_count W hG Reg g n hg hn hs hA X,
    ← ξ.count_spec ℝ≥0 (nnrealPrefixWindow t)]
  change (sourceDenseSpectrumPointAg W hG Reg g n X).toMeasure (Iic t) ≤ _
  have hm : Measurable (scaleEnergy (supercriticalScale P g n) hA.le) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g n hg hn X hs,
    actualScaledPoint, packageMeasure_toMeasure, actualScaledMeasure,
    Measure.map_apply hm measurableSet_Iic]
  exact measure_mono (subset_univ _)

private lemma scale_pos_of_dense {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    0 < supercriticalScale P g n := by
  unfold supercriticalScale
  have hP : 0 < physicalP := by unfold physicalP; positivity
  exact mul_pos hP (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g n hg hn)
    (dense_parameters_positive P g n hg hn).2.2.2.1))

private lemma rank_scaled {g n k : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0))
    (hk : k < (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n))) :
    (physicalP * denseS P g n) * sourceDensePositiveQuarterRank W hG Reg g n k X =
      (orderedPoint (sourceDenseSpectrumPoint W hG Reg g n X) k).toReal := by
  have hA : 0 < supercriticalScale P g n := scale_pos_of_dense hg hn
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hPS := mul_pos hP (dense_parameters_positive P g n hg hn).2.2.2.2
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  let a := denseSpectrumScaleRatio (P := P) g n hg hn
  let ξ := sourceDenseSpectrumPointAg W hG Reg g n X
  have hξ : sourceDenseSpectrumPoint W hG Reg g n X = pointMeasureDilation a ξ := by
    dsimp only [ξ]
    rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g n hg hn X hs,
      sourceDenseSpectrumPoint, dite_eq_left ⟨hg, hn⟩]
  have hfin : orderedPoint ξ k ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top
    ((orderedPoint_le_iff ξ k _).mpr hk)
  have ha : (a.val : ℝ) = physicalP * denseS P g n / supercriticalScale P g n :=
    Real.coe_toNNReal _ (div_pos hPS hA).le
  rw [hξ, dilated_orderedPoint_real a ξ k hfin, ha]
  dsimp only [ξ]
  rw [← source_dense_positive_quarter_rank_eq_ordered W hG Reg g n k X hA hk,
    ← mul_assoc, div_mul_cancel₀ _ hA.ne']

private theorem law_of_good_ranks (n : ℕ → ℕ) (hn : DenseGrowth n) (r : ℕ)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (Y : ∀ g, G.Moduli g (n g) (fun _ => 0) → PointMeasure ℝ≥0)
    (hY : ∀ g, Measurable (Y g))
    (hLaw : LawConverges (fun g => wpProbability G g (n g)) Y Q id)
    (s : ℕ → ℝ)
    (hseq : ∀ᶠ g in atTop, ∀ X, r < (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g (n g))) →
      ∀ i : Fin r, s g * sourceDensePositiveQuarterRank W hG Reg g (n g) i.val X =
        (orderedPoint (Y g X) i.val).toReal)
    (hbad : Tendsto (fun g => wpProbability G g (n g)
      {X | orderedPoint (sourceDenseSpectrumPointAg W hG Reg g (n g) X) r = ∞}) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => s g * sourceDensePositiveQuarterRank W hG Reg g (n g) i.val X)
      Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  let E (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | orderedPoint (sourceDenseSpectrumPointAg W hG Reg g (n g) X) r = ∞}
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hYLaw := source_ordered_real_spectrum_law_of_point_law n hn r Y hY Q hQ hLaw
  refine lawConverges_of_eq_off_bad_events _ _ _ _ _ hprob ?_ ?_ E ?_ ?_ ?_ hYLaw
  · exact Eventually.of_forall fun g => (Measurable.of_eval fun i =>
      measurable_const.mul (source_dense_positive_quarter_rank_measurable W hG Reg g (n g)
        (i : Fin r).val)).aemeasurable
  · exact Eventually.of_forall fun g => (Measurable.of_eval fun i =>
      ENNReal.measurable_toReal.comp
        ((continuous_orderedPoint (i : Fin r).val).measurable.comp (hY g))).aemeasurable
  · refine Eventually.of_forall fun g => ?_
    have hm : Measurable (sourceDenseSpectrumPointAg W hG Reg g (n g)) :=
      (pointMeasureDilation_continuous_fixed _).measurable.comp
        (sourceDenseSpectrumPoint_measurable W hG Reg g (n g))
    exact ((continuous_orderedPoint r).measurable.comp hm) (measurableSet_singleton ∞)
  · filter_upwards [hseq, eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g heq hg hng
    intro X hx
    funext i
    exact heq X (rank_present_of_finite W hG Reg hg hng X
      (scale_pos_of_dense hg hng) hx) i
  · simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real, E] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hbad

/-- Capping an absent positive rank at one quarter has no effect on the
two ordinary real-vector limits. The missing-rank probability tends to zero. -/
theorem source_dense_positive_rank_laws (n : ℕ → ℕ) (hn : DenseGrowth n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hPS : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hG Reg g (n g)) Q id) (r : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
        (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g (n g))) ≤ r}) atTop (𝓝 0) ∧
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => (physicalP * denseS P g (n g)) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) i.val X)
      Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => supercriticalScale P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) i.val X)
      Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  have hAg := lawConverges_sourceDenseSpectrumPointAg_of_PS W hG Reg n hn Q hPS
  have hMeas (g : ℕ) : Measurable (sourceDenseSpectrumPointAg W hG Reg g (n g)) :=
    (pointMeasureDilation_continuous_fixed _).measurable.comp
      (sourceDenseSpectrumPoint_measurable W hG Reg g (n g))
  have hbad := source_ordered_rank_absence_tendsto_zero n hn r _ hMeas Q hQ hAg
  have hg := eventually_ge_atTop (1 : ℕ)
  have hng := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  refine ⟨?_, law_of_good_ranks W hG Reg n hn r Q hQ _
    (fun g => sourceDenseSpectrumPoint_measurable W hG Reg g (n g))
    hPS (fun g => physicalP * denseS P g (n g)) ?_ hbad,
    law_of_good_ranks W hG Reg n hn r Q hQ _ hMeas hAg
      (fun g => supercriticalScale P g (n g)) ?_ hbad⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hg, hng] with g hg hng
    refine measure_mono fun X hx => ?_
    by_contra h
    exact not_lt.mpr hx (rank_present_of_finite W hG Reg hg hng X
      (scale_pos_of_dense hg hng) h)
  · filter_upwards [hg, hng] with g hg hng
    exact fun X hr i => rank_scaled W hG Reg hg hng X (i.isLt.trans hr)
  · filter_upwards [hg, hng] with g hg hng
    exact fun X hr i => source_dense_positive_quarter_rank_eq_ordered W hG Reg g (n g)
      i.val X (scale_pos_of_dense hg hng) (i.isLt.trans hr)

end WP.V5.DenseGeometry
