import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseQuarterRank

/-! The original deterministic fourth-root rate in the supercubic
branch of Appendix P.2, on the complete positive spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.V5.DenseGeometry

open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseScales

universe u v w

/-- For each original fixed positive rank, uniformly on every surface,
the rank exists below one quarter and satisfies the printed fourth-root
bound at the exact original scale. -/
theorem source_supercubic_microscopic_rank_rate
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Reg : SpectralClassicalRegularity W hG)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop atTop) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      ∀ X : G.Moduli g (n g) (fun _ => 0),
        sourceDensePositiveQuarterRank W hG Reg g (n g) k X < 1/4 ∧
        supercriticalScale P g (n g) * sourceDensePositiveQuarterRank W hG Reg g (n g) k X =
          (orderedPoint (sourceDenseSpectrumPointAg W hG Reg g (n g) X) k).toReal ∧
        supercriticalScale P g (n g) * sourceDensePositiveQuarterRank W hG Reg g (n g) k X ≤
          C * Real.sqrt (Real.sqrt ((g : ℝ)^3 / (n g : ℝ))) := by
  obtain ⟨C,hC,hCount⟩ := source_finite_puncture_microscopic_fourth_root_count W hG Reg
    hClassical n hn (k+1)
  refine ⟨C,hC,?_⟩
  let a := fun g => supercriticalScale P g (n g)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  have hA : Tendsto a atTop atTop := by
    apply ((actual_scale_quotient_tendsto P n hn₂).pos_mul_atTop hP hS).congr'
    filter_upwards [hS.eventually_gt_atTop 0] with g hg
    exact div_mul_cancel₀ _ hg.ne'
  have hRatio : Tendsto (fun g : ℕ => (g:ℝ)^3 / (n g:ℝ)) atTop (𝓝 0) := by
    apply hSuper.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun _ => inv_div _ _
  let d := fun g : ℕ => C * Real.sqrt (Real.sqrt ((g:ℝ)^3 / (n g:ℝ)))
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hRatio)
    simpa [d,Real.sqrt_zero] using h.const_mul C
  filter_upwards [hCount,hA.eventually_ge_atTop 4,hd.eventually_lt_const zero_lt_one] with g hg ha hdg
  intro X
  have haPos : 0 < a g := lt_of_lt_of_le (by norm_num) ha
  have hdPos : 0 ≤ d g := mul_nonneg hC.le (Real.sqrt_nonneg _)
  let t := (d g).toNNReal
  have ht : (t:ℝ) = d g := Real.coe_toNNReal _ hdPos
  have hcount : k < (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
      (nnrealPrefixWindow t) := hg X
  have hRate := source_dense_positive_quarter_rank_scaled_le_of_prefix W hG Reg
    g (n g) k X haPos t hcount
  rw [ht] at hRate
  have hquarter : d g < a g/4 := by linarith
  have hRankQuarter : sourceDensePositiveQuarterRank W hG Reg g (n g) k X < 1/4 := by
    by_contra! hRank
    have hLower := mul_le_mul_of_nonneg_left hRank haPos.le
    have hUpper := hRate.trans_lt hquarter
    have heq : a g * (1/4:ℝ) = a g / 4 := by ring
    rw [heq] at hLower
    exact (not_lt_of_ge hLower) hUpper
  let ξ := sourceDenseSpectrumPointAg W hG Reg g (n g) X
  have htQuarter : t ≤ sourceDenseQuarterCap (P := P) g (n g) := by
    change t ≤ Real.toNNReal (a g / 4)
    exact Real.toNNReal_mono hquarter.le
  have hOrdered := (orderedPoint_le_iff ξ k t).mpr hcount
  have hEnough := (orderedPoint_le_iff ξ k (sourceDenseQuarterCap (P := P) g (n g))).mp
    (hOrdered.trans (ENNReal.coe_mono htQuarter))
  exact ⟨hRankQuarter,source_dense_positive_quarter_rank_eq_ordered W hG Reg g (n g) k X
    haPos hEnough,hRate⟩

end WP.V5.DenseGeometry
