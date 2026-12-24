import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseSubsequence
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit

/-! The quarter-capped original rank readout for Theorem 18.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v w

namespace WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.DenseCapCount WP.V5.DenseShifts

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG)

def sourceDenseQuarterCap (g n : ℕ) : ℝ≥0 :=
  Real.toNNReal (supercriticalScale P g n / 4)

private def sourceCappedRank (g n k : ℕ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  min (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞)
    (orderedPoint (sourceDenseSpectrumPointAg W hG Reg g n X) k)

/-- The actual positive eigenvalue of rank k+1 with its full
multiplicity. The one-quarter value is used when the rank is absent. -/
def sourceDensePositiveQuarterRank (g n k : ℕ) (X : G.Moduli g n (fun _=>0)) : ℝ :=
  if 0 < supercriticalScale P g n then
    (sourceCappedRank W hG Reg g n k X).toReal / supercriticalScale P g n
  else 1/4

private lemma sourceCappedRank_ne_top (g n k : ℕ) (X : G.Moduli g n (fun _=>0)) :
    sourceCappedRank W hG Reg g n k X ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

private lemma sourceDensePositiveQuarterRank_scaled (g n k : ℕ)
    (X : G.Moduli g n (fun _=>0)) (hA : 0 < supercriticalScale P g n) :
    supercriticalScale P g n * sourceDensePositiveQuarterRank W hG Reg g n k X =
      (sourceCappedRank W hG Reg g n k X).toReal := by
  rw [sourceDensePositiveQuarterRank, ite_eq_left hA, mul_div_cancel₀ _ hA.ne']

theorem source_dense_positive_quarter_rank_measurable (g n k : ℕ) :
    Measurable (sourceDensePositiveQuarterRank W hG Reg g n k) := by
  have hm : Measurable (sourceDenseSpectrumPointAg W hG Reg g n) :=
    (pointMeasureDilation_continuous_fixed _).measurable.comp
      (sourceDenseSpectrumPoint_measurable W hG Reg g n)
  have hq : Measurable (sourceCappedRank W hG Reg g n k) :=
    measurable_const.min ((continuous_orderedPoint k).measurable.comp hm)
  by_cases hA : 0 < supercriticalScale P g n
  · have h : sourceDensePositiveQuarterRank W hG Reg g n k = fun X =>
        (sourceCappedRank W hG Reg g n k X).toReal / supercriticalScale P g n :=
      funext fun _ => by simp only [sourceDensePositiveQuarterRank,ite_eq_left hA]
    rw [h]
    exact (ENNReal.measurable_toReal.comp hq).div measurable_const
  · have h : sourceDensePositiveQuarterRank W hG Reg g n k = fun _ => (1:ℝ)/4 :=
      funext fun _ => by simp only [sourceDensePositiveQuarterRank,ite_eq_right hA]
    rw [h]
    exact measurable_const

/-- Below one quarter the actual rank and the original closed prefix
count agree, including atoms at the threshold and multiplicities. -/
theorem source_dense_positive_quarter_rank_prefix_iff (g n k : ℕ)
    (X : G.Moduli g n (fun _=>0)) (hA : 0 < supercriticalScale P g n)
    (t : ℝ≥0) (ht : (t:ℝ) < supercriticalScale P g n / 4) :
    supercriticalScale P g n * sourceDensePositiveQuarterRank W hG Reg g n k X ≤ (t:ℝ) ↔
      k < (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0 (nnrealPrefixWindow t) := by
  have hc : (t:ℝ≥0∞) < (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe, ←NNReal.coe_lt_coe,sourceDenseQuarterCap,
      Real.coe_toNNReal _ (by positivity)]
    exact ht
  rw [sourceDensePositiveQuarterRank_scaled W hG Reg g n k X hA,
    ←ENNReal.coe_toReal, ENNReal.toReal_le_toReal (sourceCappedRank_ne_top W hG Reg g n k X)
      ENNReal.coe_ne_top,sourceCappedRank,min_le_iff]
  simpa only [not_le_of_gt hc,false_or] using orderedPoint_le_iff
    (sourceDenseSpectrumPointAg W hG Reg g n X) k t

/-- A closed physical prefix containing rank `k + 1` bounds the
    capped rank even when the prefix reaches the quarter threshold. -/
theorem source_dense_positive_quarter_rank_scaled_le_of_prefix (g n k : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (hA : 0 < supercriticalScale P g n)
    (t : ℝ≥0)
    (hcount : k < (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0 (nnrealPrefixWindow t)) :
    supercriticalScale P g n * sourceDensePositiveQuarterRank W hG Reg g n k X ≤ (t : ℝ) := by
  have hpoint := (orderedPoint_le_iff (sourceDenseSpectrumPointAg W hG Reg g n X) k t).mpr hcount
  have hrank : sourceCappedRank W hG Reg g n k X ≤ (t : ℝ≥0∞) :=
    (min_le_right _ _).trans hpoint
  rw [sourceDensePositiveQuarterRank_scaled W hG Reg g n k X hA, ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hrank

/-- The closed prefix at the scaled quarter contains the full
positive low-energy spectrum of this very source operator. -/
theorem source_dense_positive_point_total_count (g n : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (hs : WP.Stable g n)
    (hA : 0 < supercriticalScale P g n) (X : G.Moduli g n (fun _=>0)) :
    ((sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n)) : ℝ≥0∞) =
      actualLowVariable (literalFamily W hG g n hs) X univ := by
  let ξ := sourceDenseSpectrumPointAg W hG Reg g n X
  let t := sourceDenseQuarterCap (P := P) g n
  change (ξ.count ℝ≥0 (nnrealPrefixWindow t):ℝ≥0∞) = _
  rw [←ξ.count_spec ℝ≥0 (nnrealPrefixWindow t)]
  change ξ.toMeasure (Iic t) = _
  dsimp only [ξ]
  rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g n hg hn X hs,
    actualScaledPoint,packageMeasure_toMeasure,actualScaledMeasure]
  let a := supercriticalScale P g n
  let f := scaleEnergy a (supercriticalScale_nonnegative P g n)
  have hm : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  change ((actualLowVariable (literalFamily W hG g n hs) X).map f) (Iic t) = _
  rw [Measure.map_apply hm measurableSet_Iic]
  have hf : f ⁻¹' Iic t = univ := by
    apply Set.eq_univ_of_forall
    intro z
    change f z ≤ t
    rw [←NNReal.coe_le_coe]
    change a*z.val ≤ (t:ℝ)
    rw [show (t:ℝ) = a/4 from Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left z.property.2.le hA.le).trans_eq (by ring)
  rw [hf]

/-- When the original positive spectrum contains the requested rank,
the capped readout is that same actual order statistic. -/
theorem source_dense_positive_quarter_rank_eq_ordered (g n k : ℕ)
    (X : G.Moduli g n (fun _=>0)) (hA : 0 < supercriticalScale P g n)
    (hEnough : k < (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n))) :
    supercriticalScale P g n * sourceDensePositiveQuarterRank W hG Reg g n k X =
      (orderedPoint (sourceDenseSpectrumPointAg W hG Reg g n X) k).toReal := by
  rw [sourceDensePositiveQuarterRank_scaled W hG Reg g n k X hA,sourceCappedRank,
    min_eq_right ((orderedPoint_le_iff _ _ _).mpr hEnough)]

/-- The paper's fallback is exactly one quarter if the actual
below-quarter positive point measure has at most k points. -/
theorem source_dense_positive_quarter_rank_fallback (g n k : ℕ)
    (X : G.Moduli g n (fun _=>0)) (hA : 0 < supercriticalScale P g n)
    (hFew : (sourceDenseSpectrumPointAg W hG Reg g n X).count ℝ≥0
      (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g n)) ≤ k) :
    sourceDensePositiveQuarterRank W hG Reg g n k X = 1/4 := by
  have hr : ¬ orderedPoint (sourceDenseSpectrumPointAg W hG Reg g n X) k ≤
      (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞) := by
    rw [orderedPoint_le_iff]
    exact not_lt_of_ge hFew
  rw [sourceDensePositiveQuarterRank,ite_eq_left hA,sourceCappedRank,
    min_eq_left (le_of_lt (lt_of_not_ge hr)),ENNReal.coe_toReal,sourceDenseQuarterCap,
    Real.coe_toNNReal _ (by positivity)]
  field_simp [hA.ne']

/-- The actual shortfall estimates imply the statement (18.2) for
each original quarter-capped positive rank on the same WP source. -/
theorem source_dense_rank_collapse_of_prefix (n : ℕ → ℕ) (hn : DenseGrowth n)
    (k : ℕ)
    (hPrefix : ∀ t : ℝ≥0, 0 < t →
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n (k+1) t) atTop (𝓝 0)) :
    ∀ e : ℝ, 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) k X|}) atTop (𝓝 0) := by
  intro e he
  let t := Real.toNNReal e
  have ht : 0 < t := Real.toNNReal_pos.mpr he
  have hE : (t:ℝ) = e := Real.coe_toNNReal _ he.le
  apply ENNReal.tendsto_nhds_zero.mpr
  intro u hu
  filter_upwards [(hPrefix t ht).eventually_lt_const hu,
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hsmall hg hn₂
  have hA : 0 < supercriticalScale P g (n g) := by
    unfold supercriticalScale physicalP
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g (n g) hg hn₂)
      (dense_parameters_positive P g (n g) hg hn₂).2.2.2.1))
  refine (measure_mono ?_).trans hsmall.le
  intro X hX
  have hscaled := sourceDensePositiveQuarterRank_scaled W hG Reg g (n g) k X hA
  change e < |supercriticalScale P g (n g) *
    sourceDensePositiveQuarterRank W hG Reg g (n g) k X| at hX
  have hnonneg : 0 ≤ supercriticalScale P g (n g) *
      sourceDensePositiveQuarterRank W hG Reg g (n g) k X := by
    rw [hscaled]
    exact ENNReal.toReal_nonneg
  rw [abs_of_nonneg hnonneg,←hE] at hX
  change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) < k+1
  by_contra! hCount
  exact hX.not_ge (source_dense_positive_quarter_rank_scaled_le_of_prefix W hG Reg
    g (n g) k X hA t hCount)

/-- The printed logarithmic collapse window implies the dense-growth
condition used in the separate asymptotic estimates. -/
theorem collapseWindow_denseGrowth (n : ℕ → ℕ) (hw : CollapseWindow n) : DenseGrowth n := by
  have hcast : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun g : ℕ => (Real.log (g:ℝ))^4/(g:ℝ)^2) atTop (𝓝 0) := by
    have h₀ := isLittleO_log_rpow_rpow_atTop (s := 2) 4 (by norm_num)
    have h := h₀.tendsto_div_nhds_zero.comp hcast
    simpa only [Function.comp_def,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,Real.rpow_two] using h
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [hw.eventually_ge_atTop M,hsmall.eventually_lt_const zero_lt_one,
    eventually_ge_atTop (1:ℕ)] with g hM hsmall hg
  have hg₀ : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have he : (n g:ℝ) * Real.log (g:ℝ)^4 / (g:ℝ)^3 =
      (n g:ℝ)/(g:ℝ) * (Real.log (g:ℝ)^4/(g:ℝ)^2) := by
    field_simp [hg₀.ne']
  exact hM.trans (he.le.trans (mul_le_of_le_one_right
    (div_nonneg (Nat.cast_nonneg _) hg₀.le) hsmall.le))

/-- The rank and vague compact-mass conclusions of Theorem 18.1
on the original spectrum, after the two marked cutoff branches. -/
theorem original_dense_rank_and_nontight_of_cutoff_branches
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hw : CollapseWindow n)
    (hSub : ∀ (k : ℕ) (t : ℝ≥0), 0 < t → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      Tendsto (fun j => (n (a j):ℝ)/(a j:ℝ)^3) atTop (𝓝 0) →
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n (k+1) t ∘ a) atTop (𝓝 0))
    (hCubic : ∀ (k : ℕ) (t : ℝ≥0), 0 < t → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∀ c : ℝ, 0 < c →
      Tendsto (fun j => (n (a j):ℝ)/(a j:ℝ)^3) atTop (𝓝 c) →
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n (k+1) t ∘ a) atTop (𝓝 0)) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) k X|}) atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K →
      Tendsto (fun g => wpProbability G g (n g)
        {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K}) atTop (𝓝 0)) := by
  have hn := collapseWindow_denseGrowth n hw
  have hp (k : ℕ) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n (k+1) t) atTop (𝓝 0) :=
    source_dense_scaled_levels_collapse_of_two_branches W hG Reg hClassical n hn hw
      (k+1) t ht (hSub k t ht) (hCubic k t ht)
  refine ⟨fun k => source_dense_rank_collapse_of_prefix W hG Reg n hn k (hp k),?_⟩
  apply source_dense_collapse_no_compact_spectral_mass W hG Reg n
  intro r
  cases r with
  | zero =>
      unfold sourceCollapsePrefixShortfall
      simp
  | succ k => exact hp k 1 zero_lt_one

end WP.V5.DenseGeometry
