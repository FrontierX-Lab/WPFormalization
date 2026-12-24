import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicCapTightness
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseQuarterRank
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.FinitePunctureGenusBound

/-! Corollary 18.4's first fixed number of positive eigenvalues. The cap
argument and the finite-puncture genus bound meet on the original A scale. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.Probability WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.DenseCuspZero
open WP.V5.Stage1.PruningCapScoreComparison
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)

include Cuts in
/-- Fixed-order upper tightness at the original A scale throughout dense
growth. The only added classical source is the finite-puncture GNY form
bound, since it suffices for tightness in the complementary cubic range. -/
theorem source_dense_fixed_order_microscopic_tightness
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ᶠ g in atTop,
      wpProbability G g (n g)
        {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
          (nnrealPrefixWindow M) < j} ≤ ENNReal.ofReal ε := by
  let p := fun (g : ℕ) (M : ℝ≥0) => wpProbability G g (n g)
    {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) < j}
  change ∃ M : ℝ≥0, 0 < M ∧ ∀ᶠ g in atTop, p g M ≤ ENNReal.ofReal ε
  by_contra hContra
  have hFail (M : ℝ≥0) (hM : 0 < M) (N : ℕ) :
      ∃ g ≥ N, ENNReal.ofReal ε < p g M := by
    by_contra h
    apply hContra
    refine ⟨M,hM,eventually_atTop.mpr ⟨N,fun g hg => le_of_not_gt ?_⟩⟩
    exact fun hE => h ⟨g,hg,hE⟩
  have hp (g : ℕ) : Antitone (p g) := by
    intro L M hLM
    apply measure_mono
    intro X hX
    have hCount := (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count_mono
      (nnrealPrefixWindow L) (nnrealPrefixWindow M) (Iic_subset_Iic.mpr hLM)
    exact hCount.trans_lt hX
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have hδ (k) : 0 < δ k := by dsimp [δ]; positivity
  choose M hM hHigh using fun k =>
    source_nonsubcubic_microscopic_bound W hG Reg hClassical n hn (δ k) (hδ k) j
  choose N hN using fun k => eventually_atTop.mp (hHigh k)
  let R := fun k => max (M k) ((k+1:ℕ):ℝ≥0)
  have hR (k) : 0 < R k := (hM k).trans_le (le_max_left _ _)
  choose a ha hBad using fun k => hFail (R k) (hR k) (max k (N k))
  have haTop : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact (le_max_left _ _).trans (ha k)
  have hSmall (k) : (n (a k):ℝ)/(a k:ℝ)^3 < δ k := by
    by_contra! hLarge
    have hCount := hN k (a k) ((le_max_right _ _).trans (ha k)) hLarge
    have hEmpty :
        {X : G.Moduli (a k) (n (a k)) (fun _ => 0) |
          (sourceDenseSpectrumPointAg W hG Reg (a k) (n (a k)) X).count ℝ≥0
            (nnrealPrefixWindow (R k)) < j} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro X hX
      change (sourceDenseSpectrumPointAg W hG Reg (a k) (n (a k)) X).count ℝ≥0
        (nnrealPrefixWindow (R k)) < j at hX
      apply not_le_of_gt hX
      refine (hCount X).trans ((sourceDenseSpectrumPointAg W hG Reg (a k) (n (a k)) X).count_mono
        (nnrealPrefixWindow (M k)) (nnrealPrefixWindow (R k)) ?_)
      exact Iic_subset_Iic.mpr (le_max_left _ _)
    have hZero : p (a k) (R k) = 0 := by dsimp only [p]; rw [hEmpty,measure_empty]
    exact (not_lt_of_ge ((by positivity : 0 ≤ ENNReal.ofReal ε))) (hZero ▸ hBad k)
  let n' := fun g : ℕ => if g ∈ range a then n g else g^2
  have hCast : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : DenseGrowth n' := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [hn.eventually_ge_atTop c,hCast.eventually_ge_atTop c,eventually_ge_atTop (1:ℕ)]
      with g hg hCg h1
    have hR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    change c ≤ (n' g:ℝ)/(g:ℝ)
    by_cases ha : g ∈ range a
    · simpa only [n',ite_eq_left ha] using hg
    · rw [show n' g = g^2 from ite_eq_right ha,Nat.cast_pow,pow_two,mul_div_cancel_right₀ _ hR.ne']
      exact hCg
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right atTop (1:ℝ) hCast).inv_tendsto_atTop
    apply h.congr'
    exact Eventually.of_forall fun k => (one_div ((k:ℝ)+1)).symm
  have hd' : Tendsto (fun g : ℕ => (n' g:ℝ)/(g:ℝ)^3) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      exact Eventually.of_forall fun _ => hy.trans_le (by positivity)
    · intro y hy
      obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (hδ0.eventually_lt_const hy)
      have hinv := hCast.inv_tendsto_atTop
      have hinvSmall := hinv.eventually_lt_const hy
      filter_upwards [eventually_ge_atTop ((Finset.range k₀).sup a + 1),
        eventually_ge_atTop (1:ℕ),hinvSmall] with g hG h1 hInv
      by_cases hmem : g ∈ range a
      · obtain ⟨k,rfl⟩ := hmem
        have hk : k₀ ≤ k := by
          by_contra! hlt
          have hle := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
          omega
        simpa only [n',ite_eq_left (mem_range_self _)] using (hSmall k).trans (hk₀ k hk)
      · have hR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
        have hEq : (n' g:ℝ)/(g:ℝ)^3 = (g:ℝ)⁻¹ := by
          simp only [n',ite_eq_right hmem,Nat.cast_pow]
          field_simp [hR.ne']
        rw [hEq]
        exact hInv
  obtain ⟨M',_,hSub⟩ := source_subcubic_fixed_order_microscopic_tightness T A AC Cuts
    B W hG Reg C MI n' hn' hd' j ε hε
  have hNat : Tendsto (fun k : ℕ => ((k:ℝ≥0))) atTop atTop := tendsto_natCast_atTop_atTop
  have hRlarge : ∀ᶠ k in atTop, M' ≤ R k := by
    filter_upwards [hNat.eventually_ge_atTop M'] with k hk
    exact hk.trans ((by exact_mod_cast (Nat.le_succ k) : (k:ℝ≥0) ≤ (k+1:ℕ)).trans (le_max_right _ _))
  obtain ⟨k,hk,hRk⟩ := ((haTop.eventually hSub).and hRlarge).exists
  have hCount : p (a k) M' ≤ ENNReal.ofReal ε := by
    have hEq : n' (a k) = n (a k) := ite_eq_left (mem_range_self k)
    change wpProbability G (a k) (n' (a k))
      {X | (sourceDenseSpectrumPointAg W hG Reg (a k) (n' (a k)) X).count ℝ≥0
        (nnrealPrefixWindow M') < j} ≤ ENNReal.ofReal ε at hk
    rw [hEq] at hk
    exact hk
  exact (not_lt_of_ge ((hp (a k) hRk).trans hCount)) (hBad k)

include Cuts in
/-- Fixed-order tightness at the original scale S throughout dense growth.
    The positive rank `j + 1` uses the actual closed spectrum with multiplicity. -/
theorem source_dense_positive_quarter_rank_S_tightness
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ g in atTop,
      R < denseS P g (n g) / 4 ∧
      MeasurableSet {X | R < denseS P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) j X} ∧
      wpProbability G g (n g)
        {X | R < denseS P g (n g) * sourceDensePositiveQuarterRank W hG Reg g (n g) j X} ≤
          ENNReal.ofReal ε := by
  obtain ⟨M,hM,hcount⟩ := source_dense_fixed_order_microscopic_tightness A T AC Cuts B W hG Reg
    C MI hClassical n hn (j+1) ε hε
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hP₂ := half_pos hP
  let R := (M : ℝ) / (physicalP / 2)
  have hR : 0 < R := div_pos (by exact_mod_cast hM) hP₂
  have hCusp := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hscale := (actual_scale_quotient_tendsto P n hCusp).eventually_const_lt (half_lt_self hP)
  have hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hs : Real.sqrt (g : ℝ) ≤ (g : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs
  have hwindow := (denseS_tendsto_atTop P n hfast).eventually_ge_atTop (4 * R + 1)
  refine ⟨R,hR,?_⟩
  filter_upwards [hcount,hCusp,hscale,eventually_ge_atTop (1 : ℕ),hwindow]
    with g hcountg hn₂ hscaleg hg hwindowg
  refine ⟨by linarith, measurableSet_lt measurable_const
    (measurable_const.mul (source_dense_positive_quarter_rank_measurable W hG Reg g (n g) j)), ?_⟩
  have hS := (dense_parameters_positive P g (n g) hg hn₂).2.2.2.2
  have hAS : physicalP / 2 * denseS P g (n g) ≤ supercriticalScale P g (n g) :=
    (le_div_iff₀ hS).mp hscaleg.le
  have hA : 0 < supercriticalScale P g (n g) := (mul_pos hP₂ hS).trans_le hAS
  refine (measure_mono ?_).trans hcountg
  intro X hX
  change R < denseS P g (n g) * sourceDensePositiveQuarterRank W hG Reg g (n g) j X at hX
  change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) < j+1
  by_contra! hcard
  let rank := sourceDensePositiveQuarterRank W hG Reg g (n g) j X
  have hrank : 0 ≤ rank := by
    dsimp only [rank]
    rw [sourceDensePositiveQuarterRank, ite_eq_left hA]
    exact div_nonneg ENNReal.toReal_nonneg hA.le
  have hbound := source_dense_positive_quarter_rank_scaled_le_of_prefix W hG Reg
    g (n g) j X hA M (Nat.lt_of_succ_le hcard)
  apply hX.not_ge
  apply (le_div_iff₀ hP₂).mpr
  calc
    denseS P g (n g) * rank * (physicalP / 2) = (physicalP / 2 * denseS P g (n g)) * rank := by ring
    _ ≤ supercriticalScale P g (n g) * rank := mul_le_mul_of_nonneg_right hAS hrank
    _ ≤ (M : ℝ) := hbound

/-- A subquarter prefix contains at least j positive levels with multiplicity
and every eigenspace in that prefix is entirely residual. Such a prefix
certifies residuality of the first j positive levels, including ties. -/
def sourceResidualInitialLevels (g n j : ℕ) (X : G.Moduli g n (fun _ => 0)) : Prop :=
  ∃ (hs : Stable g n) (t : ℝ), 0 < t ∧ t < 1/4 ∧
    (j:ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X) {e | e.val ≤ t} ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ t →
      PartialSpectral.eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group
        (hG g n hs X)) lam =
        Cusps.residualEigenspace (Γ := (sourceLift W g n hs X).group)
          ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X) lam

include Cuts Reg in
/-- Whole eigenspaces in the fixed-order microscopic prefix are residual
once the same source excludes cusp vectors in all fixed windows. -/
theorem source_dense_initial_residuality_of_cuspidal_exclusion
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hExclusion : ∀ L : ℝ, 0 < L → Tendsto
      (fun g => wpProbability G g (n g) (sourceMicroscopicCuspidalEvent W hG g (n g) L))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) := by
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hA : Tendsto (fun g => supercriticalScale P g (n g)) atTop atTop := by
    have h := (actual_scale_quotient_tendsto P n hn₂).pos_mul_atTop hP hS
    apply h.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with g hg
    exact div_mul_cancel₀ _ hg.ne'
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact Eventually.of_forall fun _ => hy.trans_le zero_le
  · intro y hy
    obtain ⟨ε,hε,hyε⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < y := by
      obtain ⟨d,hd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
      exact ⟨d,ENNReal.ofReal_pos.mp hd.2.1,hd.2.2⟩
    obtain ⟨M,hM,hCount⟩ := source_dense_fixed_order_microscopic_tightness A T AC Cuts B W hG Reg
      C MI hClassical n hn j (ε/2) (half_pos hε)
    have hMr : (0:ℝ)<M := by exact_mod_cast hM
    have hCusp := (hExclusion M hMr).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
    have hq := (hA.const_div_atTop (M:ℝ)).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
    filter_upwards [hCount,hCusp,hq,hA.eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ),hn₂]
      with g hCountG hCuspG hQuarter hAg hg hng
    let E₁ := {X : G.Moduli g (n g) (fun _ => 0) |
      (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) < j}
    let E₂ := sourceMicroscopicCuspidalEvent W hG g (n g) M
    have hInc : {X : G.Moduli g (n g) (fun _ => 0) |
        ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X} ⊆ E₁ ∪ E₂ := by
      intro X hX
      by_contra hmem
      have hs : Stable g (n g) := by unfold Stable; omega
      have Hcount : j ≤ (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
          (nnrealPrefixWindow M) := Nat.le_of_not_gt (fun h => hmem (Or.inl h))
      have hNoCusp : X ∉ E₂ := fun h => hmem (Or.inr h)
      let t := (M:ℝ)/supercriticalScale P g (n g)
      apply hX
      refine ⟨hs,t,div_pos hMr hAg,hQuarter,?_,?_⟩
      · have he := (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count_spec ℝ≥0
          (nnrealPrefixWindow M)
        change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) = _ at he
        have hν : (j:ℝ≥0∞) ≤ (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) := by
          rw [he]
          exact_mod_cast Hcount
        rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g (n g) hg hng X hs] at hν
        let f := scaleEnergy (supercriticalScale P g (n g)) (supercriticalScale_nonnegative P g (n g))
        have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
        change (j:ℝ≥0∞) ≤ ((ActualOperator.lowEnergyMeasure (sourceLift W g (n g) hs X).group
          (hG g (n g) hs X)).map f) (Iic M) at hν
        rw [Measure.map_apply hf measurableSet_Iic] at hν
        have hpre : f ⁻¹' Iic M = {e : ActualOperator.LowEnergy | e.val ≤ t} := by
          ext e
          change supercriticalScale P g (n g)*e.val ≤ (M:ℝ) ↔ e.val ≤ t
          dsimp only [t]
          rw [le_div_iff₀ hAg,mul_comm]
        rwa [hpre] at hν
      · intro lam hp hlt
        exact source_eigenspace_eq_residual_of_no_cuspidal W hG
          (Reg.splitIdentification g (n g) hs X) hNoCusp hp (hlt.trans_lt hQuarter) hlt
    have hUpper : wpProbability G g (n g) {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X} ≤
        ENNReal.ofReal ε := by
      calc
        _ ≤ wpProbability G g (n g) (E₁ ∪ E₂) := measure_mono hInc
        _ ≤ wpProbability G g (n g) E₁ + wpProbability G g (n g) E₂ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hCountG hCuspG.le
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    exact hUpper.trans_lt hyε

include Cuts Reg in
/-- Corollary 18.4's fixed-order residuality assertion on all dense sequences.
The original (R.2) comparison and the precise classical finite-puncture GNY
form bound remain explicit. Every multiplicity is for the actual operator. -/
theorem source_dense_initial_residuality_of_r2
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c * min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) :=
  source_dense_initial_residuality_of_cuspidal_exclusion A T AC Cuts B W hG Reg C MI hClassical n hn
    (source_dense_microscopic_cuspidal_exclusion_of_r2 W T hG RG MI hb hc hdeep hR2 n hn) j

end WP.V5.DenseGeometry
