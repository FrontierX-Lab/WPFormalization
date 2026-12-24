import Papers.WP.Proof.Spectral.Dense.CuspPenalty.FixedScoreCapMinmax
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SourceCuspResidualProcess
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumP1
import Papers.WP.Proof.Probability.PoissonWindowMoments
import Mathlib.Probability.Moments.Variance
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

/-! Original compact-mark caps supply arbitrarily many disjoint subcritical
trials throughout the dense subcubic branch of Corollary 18.4. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.Probability WP.Probability.PoissonIntegral
open WP.RandomGeometry WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DenseScales
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointWaists WP.V5.Stage1.NestedPlanarOrbits
universe u v w z

private theorem compact_mark_mass_pos :
    0 < (capMarkGammaLaw : Measure ℝ).real (Ioc (1:ℝ) 2) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  change 0 < (volume.withDensity (gammaPDF (1/2) 1)) (Ioc (1:ℝ) 2)
  rw [withDensity_apply _ measurableSet_Ioc]
  have hmeas : Measurable (gammaPDF (1/2) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  apply (lintegral_pos_iff_support hmeas).mpr
  have h : Ioc (1:ℝ) 2 ⊆ Function.support (gammaPDF (1/2) 1) := by
    intro x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx.1
    apply ne_of_gt
    rw [gammaPDF_of_nonneg hx₀.le]
    positivity
  have hpos : 0 < ((volume : Measure ℝ).restrict (Ioc (1:ℝ) 2)) (Ioc (1:ℝ) 2) := by
    rw [Measure.restrict_apply_self,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.trans_le (measure_mono h)

private theorem compact_mark_window_mean (L : ℝ≥0) :
    (compactMarkScoreIntensity 1 2).real (Iic L) =
      (capMarkGammaLaw : Measure ℝ).real (Ioc (1:ℝ) 2)*(L:ℝ)^2 := by
  simp only [measureReal_def,compactMarkScoreIntensity,Measure.smul_apply,smul_eq_mul,
    quadraticLengthIntensity_Iic,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg (L:ℝ))]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The literal compact-mark count from Lemma 18.2 supplies any fixed number
of caps in an original bounded score window with arbitrarily high probability. -/
theorem subcubic_fixed_score_cap_shortfall
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ᶠ g in atTop,
      wpProbability G g (n g) {X | capScoreCount H X (L:ℝ) (Ioc (1:ℝ) 2) < j+1}
        ≤ ENNReal.ofReal (ε/2) := by
  obtain ⟨Q,hQ,hLaw⟩ := original_compact_cap_prefix_poisson_laws H T C MI n hn hsub
    1 2 (by norm_num) (by norm_num)
  let c := (capMarkGammaLaw : Measure ℝ).real (Ioc (1:ℝ) 2)
  have hc : 0 < c := compact_mark_mass_pos
  have hmean := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hmean.const_mul_atTop hc).eventually_ge_atTop
    (max (2*((j+1:ℕ):ℝ)) (16/ε)))
  let L : ℝ≥0 := (N+1:ℕ)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  let W := nnrealPrefixWindow L
  let m := (compactMarkScoreIntensity 1 2).real (Iic L)
  have hlarge : max (2*((j+1:ℕ):ℝ)) (16/ε) ≤ m := by
    rw [show m = _ from compact_mark_window_mean L]
    simpa only [L,NNReal.coe_natCast,Function.comp_apply] using hN (N+1) (by omega)
  have hcount : 2*((j+1:ℕ):ℝ) ≤ m := (le_max_left _ _).trans hlarge
  have hquant : 16/ε ≤ m := (le_max_right _ _).trans hlarge
  have hm : 0 < m := (div_pos (by norm_num) hε).trans_le hquant
  let XQ := fun ξ : PointMeasure ℝ≥0 => (ξ.count ℝ≥0 W : ℝ)
  have hCheb := meas_ge_le_variance_div_sq
    (poisson_count_memLp (compactMarkScoreIntensity 1 2) Q hQ W 2) (half_pos hm)
  have hMean : (∫ ξ, XQ ξ ∂(Q : Measure _)) = m :=
    poisson_count_mean (compactMarkScoreIntensity 1 2) Q hQ W
  have hVar : variance XQ (Q : Measure _) = m :=
    poisson_count_variance (compactMarkScoreIntensity 1 2) Q hQ W
  change (Q : Measure (PointMeasure ℝ≥0))
      {ξ | m/2 ≤ |XQ ξ - ∫ ξ, XQ ξ ∂(Q : Measure _)|} ≤
    ENNReal.ofReal (variance XQ (Q : Measure _) / (m/2)^2) at hCheb
  rw [hMean,hVar] at hCheb
  let AQ := {ξ : PointMeasure ℝ≥0 | ξ.count ℝ≥0 W < j+1}
  have hInc : AQ ⊆ {ξ : PointMeasure ℝ≥0 | m/2 ≤ |XQ ξ-m|} := by
    intro ξ hξ
    have hξ' : XQ ξ ≤ ((j+1:ℕ):ℝ) := by
      dsimp only [XQ]
      exact_mod_cast (Nat.le_of_lt hξ)
    change m/2 ≤ |XQ ξ-m|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h4 : m/(m/2)^2 ≤ ε/4 := by
    rw [show m/(m/2)^2 = 4/m by field_simp [hm.ne']; norm_num]
    apply (div_le_iff₀ hm).mpr
    have h := (div_le_iff₀ hε).mp hquant
    nlinarith
  have hQprob : (Q : Measure (PointMeasure ℝ≥0)).real AQ ≤ ε/4 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      ((measure_mono hInc).trans (hCheb.trans (ENNReal.ofReal_le_ofReal h4))) |>.trans
        (ENNReal.toReal_ofReal (by positivity)).le
  let A := fun g => {X : G.Moduli g (n g) (fun _ => 0) | capScoreCount H X (L:ℝ) (Ioc (1:ℝ) 2) < j+1}
  let f₀ : (Fin 1 → ℕ) → ℝ := {a : Fin 1 → ℕ | a 0 < j+1}.indicator 1
  let f := BoundedContinuousFunction.ofNormedAddCommGroup f₀ continuous_of_discreteTopology 1
    (fun a => by dsimp [f₀]; rw [indicator_apply]; split_ifs <;> norm_num)
  have hT := hLaw 1 (fun _ => L) f
  have hTarget : (∫ ξ : PointMeasure ℝ≥0, f (fun _ : Fin 1 => ξ.count ℝ≥0 W) ∂(Q : Measure (PointMeasure ℝ≥0))) =
      (Q : Measure (PointMeasure ℝ≥0)).real AQ := by
    change (∫ ξ, AQ.indicator 1 ξ ∂(Q : Measure _)) = _
    apply integral_indicator_one
    exact measurableSet_lt (pointMeasure_vague_count_measurable W) measurable_const
  have hEvent : ∀ᶠ g in atTop, (∫ X, f (fun _ : Fin 1 =>
      (originalCapScorePoint H X (Ioc (1:ℝ) 2)).count ℝ≥0 W) ∂wpProbability G g (n g)) =
        (wpProbability G g (n g)).real (A g) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    simp only [W, originalCapScorePoint_prefix_count H hg hng]
    change (∫ X, (A g).indicator 1 X ∂wpProbability G g (n g)) = _
    apply integral_indicator_one
    exact measurableSet_lt (capScoreCount_measurable H g (n g) (L:ℝ) (Ioc (1:ℝ) 2)) measurable_const
  rw [hTarget] at hT
  have hConv := hT.congr' hEvent
  have hlim := hConv.eventually_lt_const (show (Q : Measure (PointMeasure ℝ≥0)).real AQ < ε/2 by linarith)
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  filter_upwards [hlim,hprob] with g hg hpg
  let _ := hpg
  have hfinite : wpProbability G g (n g) (A g) ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.ofReal_toReal hfinite) ▸ ENNReal.ofReal_le_ofReal hg.le


open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.ActualSourceNoncompact

/-- The fixed-order positive spectral levels have tight original A-scaled
upper bounds on the full subcubic dense branch. The proof is independent of M.1,
R.2, and the logarithmic persistence criterion. -/
theorem source_subcubic_fixed_order_microscopic_tightness
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ᶠ g in atTop,
      wpProbability G g (n g)
        {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
          (nnrealPrefixWindow M) < j} ≤ ENNReal.ofReal ε := by
  obtain ⟨L,hL,hCaps⟩ := subcubic_fixed_score_cap_shortfall T C MI n hn hsub j ε hε
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let b := min (Real.pi/6) ((2*Real.exp 1)⁻¹)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  let δ := min (b/4) (min 1 (Real.arsinh 1))
  have hArc : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr zero_lt_one
  have hδ : 0 < δ := lt_min (by positivity) (lt_min zero_lt_one hArc)
  have hShort : δ < 2*Real.arsinh 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let M : ℝ≥0 := ⟨4*physicalP*(L:ℝ)/Real.pi^2, by positivity⟩
  have hM : 0 < M := by
    change (0:ℝ) < 4*physicalP*(L:ℝ)/Real.pi^2
    positivity
  refine ⟨M,hM,?_⟩
  have hBad₀ := subcubic_fixed_score_nested_pair_probability T MI n hn hsub
    (L/physicalP) δ (by positivity) hδ.le ((min_le_right _ _).trans (min_le_left _ _))
  have hBad := hBad₀.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hStar := subcubic_fixed_score_caps_actual_star T C n hn hsub L 1 2 δ hLr.le hδ hShort
  have hScale := actual_scale_quotient_tendsto P n ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)
  have hUpper := hScale.eventually_lt_const (show physicalP < 2*physicalP by linarith)
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  let t := fun g => 2*(L:ℝ)/(Real.pi^2*denseS P g (n g))
  have ht : Tendsto t atTop (𝓝 0) := by
    have hc := hS.const_div_atTop (2*(L:ℝ)/Real.pi^2)
    apply hc.congr'
    exact Eventually.of_forall fun g => by dsimp only [t]; ring
  filter_upwards [hCaps,hBad,hStar,hUpper,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hCapsG hBadG hStarG hUpperG hquarter hg hng
  let Bad := retainedPairEvent T (g := g) (n := n g) ((L/physicalP)/denseS P g (n g)) δ
  let AQ := {X : G.Moduli g (n g) (fun _ => 0) | capScoreCount H X L (Ioc (1:ℝ) 2) < j+1}
  have hInc : {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
      (nnrealPrefixWindow M) < j} ⊆ AQ ∪ Bad := by
    intro X hX
    by_contra hnot
    have hA : j+1 ≤ capScoreCount H X L (Ioc (1:ℝ) 2) :=
      Nat.le_of_not_gt (fun h => hnot (Or.inl h))
    obtain ⟨γ,o,root,U,ho,hroot,hstar⟩ := hStarG X (fun h => hnot (Or.inr h))
    have hs : Stable g (n g) := by unfold Stable; omega
    let l := sourceLift W g (n g) hs X
    have hSg := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
    have htg : 0 < t g := by dsimp only [t]; positivity
    have ht₀ : (L:ℝ)/denseS P g (n g) ≤ t g*Real.pi^2/2 := by
      dsimp only [t]
      field_simp [Real.pi_ne_zero,hSg.ne']
      norm_num
    have hnc := actual_source_cusp_not_compact W g (n g) hs X (by omega)
    have hRootPos : 0 < (T.cut o).genus root := by rw [hroot]; omega
    have hCount := actual_fixed_score_cap_minmax A T AC Cuts o X γ ho l hg hng
      root hRootPos U (fun i => (hstar i).2.1) (fun i => (hstar i).2.2.1)
      (fun i => (hstar i).2.2.2.1) (fun i => (hstar i).2.2.2.2.2.2.1)
      L b δ (t g) hb (min_le_right _ _) (min_le_left _ _) (min_le_left _ _) htg hquarter
      (fun i => (hstar i).1) (fun i => (hstar i).2.2.2.2.1) ht₀ (hG g (n g) hs X) hnc
    have hAM : supercriticalScale P g (n g) * t g ≤ (M:ℝ) := by
      change _ ≤ 4*physicalP*(L:ℝ)/Real.pi^2
      calc
        _ = (supercriticalScale P g (n g)/denseS P g (n g))*(2*(L:ℝ)/Real.pi^2) := by
          dsimp only [t]
          ring
        _ ≤ (2*physicalP)*(2*(L:ℝ)/Real.pi^2) :=
          mul_le_mul_of_nonneg_right hUpperG.le (by positivity)
        _ = _ := by ring
    let f := scaleEnergy (supercriticalScale P g (n g)) (supercriticalScale_nonnegative P g (n g))
    have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
    have hp : {e : ActualOperator.LowEnergy | e.val ≤ t g} ⊆ f ⁻¹' Iic M := by
      intro e he
      change supercriticalScale P g (n g)*e.val ≤ (M:ℝ)
      exact (mul_le_mul_of_nonneg_left he (supercriticalScale_nonnegative P g (n g))).trans hAM
    have hcountJ : (j:ℝ≥0∞) ≤ (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) := by
      rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g (n g) hg hng X hs]
      change _ ≤ ((actualLowVariable (literalFamily W hG g (n g) hs) X).map f) (Iic M)
      rw [Measure.map_apply hf measurableSet_Iic]
      have hNat : j ≤ capScoreCount H X (L:ℝ) (Ioc (1:ℝ) 2)-1 := by omega
      exact (by exact_mod_cast hNat : (j:ℝ≥0∞) ≤
        ((capScoreCount H X (L:ℝ) (Ioc (1:ℝ) 2)-1 : ℕ):ℝ≥0∞)).trans
          (hCount.trans (measure_mono hp))
    change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) < j at hX
    have heq := (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count_spec ℝ≥0 (nnrealPrefixWindow M)
    change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) = _ at heq
    rw [heq] at hcountJ
    exact (not_le_of_gt hX) (by exact_mod_cast hcountJ)
  calc
    _ ≤ wpProbability G g (n g) (AQ ∪ Bad) := measure_mono hInc
    _ ≤ wpProbability G g (n g) AQ + wpProbability G g (n g) Bad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hCapsG hBadG.le
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end WP.V5.DenseGeometry
