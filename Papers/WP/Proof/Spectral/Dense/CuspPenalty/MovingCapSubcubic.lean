import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseResidualInitial
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyProbability
import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletCheeger

/-! Subcubic residuality using the compact-mark spectral count and the actual
cusp-zero exclusion, with multiplicities and closed spectral prefixes. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.Probability WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.DenseCuspZero WP.V5.Local.BorderedSource WP.V5.DenseScales
open WP.V5.Stage1.PruningCapScoreComparison
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)

include Cuts Reg in
/-- Fixed-order residuality throughout the subcubic dense regime. -/
theorem source_subcubic_initial_residuality_actual
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) := by
  have hbExp : b ≤ b * Real.exp 1 :=
    le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
  have hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by positivity) hb]
    exact hbExp.trans_lt hSmall
  have hE := (source_native_cusp_zero_proposition_r1 W T RG MI Slices
    compactCoreDirichletCheeger_actual hb hSmall).2 n hn
  have hExclusion (L : ℝ) (_hL : 0 < L) :=
    source_dense_microscopic_cuspidal_exclusion_of_scaled W hG b hdeep n hn L hE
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
    obtain ⟨M,hM,hCount⟩ := source_subcubic_fixed_order_microscopic_tightness T A AC Cuts B W hG Reg
      C MI n hn hsub j (ε/2) (half_pos hε)
    have hMr : (0:ℝ)<M := by exact_mod_cast hM
    have hCusp := (hExclusion M hMr).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
    have hq := (hA.const_div_atTop (M:ℝ)).eventually_lt_const (by norm_num : (0:ℝ)<1 / 4)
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
        let f := scaleEnergy (supercriticalScale P g (n g))
          (supercriticalScale_nonnegative P g (n g))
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
    have hUpper : wpProbability G g (n g)
        {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X} ≤
        ENNReal.ofReal ε := by
      calc
        _ ≤ wpProbability G g (n g) (E₁ ∪ E₂) := measure_mono hInc
        _ ≤ wpProbability G g (n g) E₁ + wpProbability G g (n g) E₂ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hCountG hCuspG.le
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    exact hUpper.trans_lt hyε

end WP.V5.DenseGeometry
