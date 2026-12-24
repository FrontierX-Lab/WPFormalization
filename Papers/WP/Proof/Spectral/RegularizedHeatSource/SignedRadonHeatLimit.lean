import Papers.WP.Proof.Spectral.RegularizedHeatSource.RealHeatApproximation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceDerivativeL1
import Mathlib.Analysis.Analytic.Uniqueness

/-! Heat transform of the same canonical signed Radon limit as (19.11).
The real-time identification uses (V.13), then holomorphy identifies the
transform on the full right half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

private theorem finite_unweight_real_heat_integrable (μ : FiniteMeasure ℝ≥0) (t s : ℝ) (hts : t ≤ s) :
    Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) (unweight_finite_radon μ t).toMeasure := by
  change Integrable _ (weightedMeasure μ.toMeasure (-t))
  refine ⟨(by fun_prop : Measurable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ)))).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral weightedMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hn (x : ℝ≥0) : (ENNReal.ofReal (Real.exp (-(-t)*(x:ℝ))))*‖Real.exp (-s*(x:ℝ))‖ₑ ≤ 1 := by
    rw [←ofReal_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      ←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_le_mul_of_nonneg_right hts x.property]
  exact (lintegral_mono (fun x => hn x)).trans_lt (by simpa only [lintegral_one] using measure_lt_top μ.toMeasure univ)

private theorem heatPrefix_integral_tendsto (μ : Measure ℝ≥0) (s : ℝ)
    (hμ : Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) μ) :
    Tendsto (fun k : ℕ => ∫ x, prefixTaper s (k:ℝ≥0) 0 x ∂μ) atTop
      (𝓝 (∫ x : ℝ≥0, Real.exp (-s*(x:ℝ)) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ)))
  · intro k
    exact (prefixTaper s (k:ℝ≥0) 0).continuous.measurable.aestronglyMeasurable
  · exact hμ
  · intro k
    apply ae_of_all
    intro x
    rw [prefixTaper_value,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (le_max_left _ _)))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
  · apply ae_of_all
    intro x
    obtain ⟨N,hN⟩ := exists_nat_ge x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    have hxx : x ≤ (k:ℝ≥0) := hN.trans (Nat.cast_le.mpr hk)
    have hp : (x:ℝ) ≤ (k:ℝ) := by exact_mod_cast hxx
    have hh : (1:ℝ) ≤ 1+(0+1)*((k:ℝ)-(x:ℝ)) := by linarith
    rw [prefixTaper_value,Nat.cast_zero,NNReal.coe_natCast,min_eq_left (hh.trans (le_max_right _ _)),mul_one]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include hGraph E hE in
/-- One intrinsic Jordan pair represents every canonical compact test and
has the original analytic transform (19.12) at every complex heat time. -/
theorem actual_wp_signed_radon_limit_heat_transform
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)) :
    ∃ J : WP.Probability.RadonDifferencePair ℝ≥0,
      J.1.toMeasure ⟂ₘ J.2.toMeasure ∧
      (∀ F : C_c(ℝ≥0,ℝ), WP.Probability.radonDifferencePairing ℝ≥0 J F = wpCompactSignedLimit M θ F) ∧
      (∀ z : ℂ, 0<z.re →
        Integrable (fun x : ℝ≥0 => heatTest z x) J.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => heatTest z x) J.2.toMeasure ∧
        ((∫ x : ℝ≥0, heatTest z x ∂J.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂J.2.toMeasure)) =
          wpRegularizedHeatLimit M θ z) := by
  obtain ⟨ν,hν⟩ := actual_wp_signed_limit_representative W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate 1 one_pos
  let p : WP.Probability.RadonDifferencePair ℝ≥0 :=
    ⟨unweight_finite_radon (ν true) 1,unweight_finite_radon (ν false) 1⟩
  have hp := finite_unweight_real_heat_integrable (ν true) 1 1 le_rfl
  have hq := finite_unweight_real_heat_integrable (ν false) 1 1 le_rfl
  let j := localJordanPair p hp hq
  have hjr : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p := localJordanPair_represents p hp hq
  have hjs := localJordanPair_mutuallySingular p hp hq
  have hPair (F : C_c(ℝ≥0,ℝ)) : WP.Probability.radonDifferencePairing ℝ≥0 j F = wpCompactSignedLimit M θ F := by
    change WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j) F = _
    rw [hjr]
    exact hν F
  have hInt (s : ℝ) (hs : 0<s) :
      Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) j.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) j.2.toMeasure := by
    obtain ⟨νₛ,hνₛ⟩ := actual_wp_signed_limit_representative W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate s hs
    let pₛ : WP.Probability.RadonDifferencePair ℝ≥0 :=
      ⟨unweight_finite_radon (νₛ true) s,unweight_finite_radon (νₛ false) s⟩
    have hS : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j =
        WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 pₛ := by
      apply WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_ext
      intro F
      exact (hPair F).trans (hνₛ F).symm
    have hLe := radonPair_jordan_minimal j pₛ hjs hS
    exact ⟨(finite_unweight_real_heat_integrable (νₛ true) s s le_rfl).mono_measure hLe.1,
      (finite_unweight_real_heat_integrable (νₛ false) s s le_rfl).mono_measure hLe.2⟩
  let J (z : ℂ) := (∫ x : ℝ≥0, heatTest z x ∂j.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂j.2.toMeasure)
  let R := wpRegularizedHeatLimit M θ
  have hJA : AnalyticOnNhd ℂ J {z : ℂ | 0<z.re} :=
    (heat_analyticOnNhd_of_integrable _ (fun s hs => (hInt s hs).1)).sub
      (heat_analyticOnNhd_of_integrable _ (fun s hs => (hInt s hs).2))
  have hRA : AnalyticOnNhd ℂ R {z : ℂ | 0<z.re} :=
    wp_regularized_heat_limit_analyticOnNhd W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate
  have hReal (s : ℝ) (hs : 0<s) : J (s:ℂ) = R (s:ℂ) := by
    let L (k : ℕ) : ℂ := wpCompactSignedLimit M θ (prefixTaper s (k:ℝ≥0) 0)
    have hJ0 : Tendsto L atTop (𝓝 (J (s:ℂ))) := by
      have hp := heatPrefix_integral_tendsto _ s (hInt s hs).1
      have hq := heatPrefix_integral_tendsto _ s (hInt s hs).2
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp (hp.sub hq)
      simp only [J,heatTest_ofReal,integral_complex_ofReal,←Complex.ofReal_sub]
      apply hh.congr'
      exact Eventually.of_forall (fun k => congrArg Complex.ofReal (hPair (prefixTaper s (k:ℝ≥0) 0)))
    obtain ⟨C,hC,hB⟩ := wp_real_heat_limit_cutoff_bound W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate s hs
    have hR0 : Tendsto L atTop (𝓝 (R (s:ℂ))) := by
      apply (tendsto_iff_norm_sub_tendsto_zero).mpr
      have hneg : Tendsto (fun y : ℝ => -(s/2)*y^1) atTop atBot :=
        tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_neg_of_pos (half_pos hs))
      have he := (Real.tendsto_exp_atBot.comp (hneg.comp tendsto_natCast_atTop_atTop)).const_mul C
      rw [mul_zero] at he
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
      apply Eventually.of_forall
      intro k
      rw [norm_sub_rev]
      have hh := hB (k:ℝ≥0)
      simp only [Function.comp_apply,pow_one] at *
      rw [show -(s/2)*(k:ℝ) = -s*(k:ℝ)/2 by ring]
      simpa only [NNReal.coe_natCast] using hh
    exact tendsto_nhds_unique hJ0 hR0
  have hFreq : ∃ᶠ z : ℂ in 𝓝[≠] (1:ℂ), J z = R z := by
    let a (k : ℕ) : ℝ := 1+1/((k:ℝ)+1)
    have hA : Tendsto a atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    let A (k : ℕ) : ℂ := a k
    have hT : Tendsto A atTop (𝓝[≠] (1:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall (fun k => ?_)⟩
      · simpa only [Complex.ofReal_one,A,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hA
      · simp only [A,mem_compl_iff,mem_singleton_iff,←Complex.ofReal_one,Complex.ofReal_inj]
        have hp : 0 < 1/((k:ℝ)+1) := by positivity
        dsimp [a]
        linarith
    have hE : ∃ᶠ z in Filter.map A atTop, J z = R z := by
      rw [frequently_map]
      exact Frequently.of_forall (fun k => hReal (a k) (by dsimp [a]; positivity))
    exact hE.filter_mono hT
  have hPre : IsPreconnected {z : ℂ | 0<z.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0:ℝ)).isPreconnected
  have hSame := hJA.eqOn_of_preconnected_of_frequently_eq hRA hPre
    (show (1:ℂ) ∈ {z : ℂ | 0<z.re} from by norm_num) hFreq
  refine ⟨j,hjs,hPair,?_⟩
  intro z hz
  have hNorm (x : ℝ≥0) : ‖heatTest z x‖ = Real.exp (-z.re*(x:ℝ)) := by
    rw [heatTest,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hMeas : StronglyMeasurable (fun x : ℝ≥0 => heatTest z x) :=
    ((heatTest_continuous z).comp NNReal.continuous_coe).measurable.stronglyMeasurable
  refine ⟨(hInt z.re hz).1.mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun x => (hNorm x).le)),
    (hInt z.re hz).2.mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun x => (hNorm x).le)),hSame hz⟩

end WP.V5.Stage1.RegularizedHeat
