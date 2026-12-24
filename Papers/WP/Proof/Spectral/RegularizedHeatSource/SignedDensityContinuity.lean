import Papers.WP.Proof.Spectral.RegularizedHeatSource.HeatDensityContinuity
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLimit

/-! Compact density intervals give a single heat-weighted approximation
bound, and the actual canonical signed Radon family is vaguely continuous. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology CompactlySupported MatrixGroups UpperHalfPlane ENNReal NNReal Polynomial

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
  (AC : AmbientCurveCompatibility A T)
  (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource S M)

include N MI AC hGraph E hE in
/-- The expected signed variation bound, passed to the canonical compact
limits with the very same actual surfaces realizing the density. -/
theorem wp_compact_signed_density_weighted_error (b : ℝ) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ Icc (0:ℝ) b, ∀ (F : C_c(ℝ≥0,ℝ)) (q : ℝ[X]) (ε : ℝ),
      0 ≤ ε →
      (∀ x : ℝ≥0, |F x - Real.exp (-1*(x:ℝ))*q.eval (Real.exp (-(x:ℝ)))| ≤
        ε*Real.exp (-1*(x:ℝ))) →
      |wpCompactSignedLimit M θ F - wpHeatPolynomialLimit M θ 1 q| ≤ ε*B := by
  have hHeat := wp_regularized_heat_density_continuousOn W S M N T MI AC 1 (by norm_num)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hHeat.mono (fun _ h => h.1) :
      ContinuousOn (fun θ => wpRegularizedHeatLimit M θ 1) (Icc 0 b))
  let K := heatVariationConstant 1*(2*Real.pi*(2*(b+1)+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity [heatVariationConstant_pos 1]
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hb⟩)
  refine ⟨D+1+K,by positivity,?_⟩
  intro θ hθ F q ε hε hq
  obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ hθ.1
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let U (i : ℕ) (X : Ω i) := actualWpRegularizedHeat W hGraph E hE X 1/(ns i:ℂ)
  let Z (i : ℕ) (X : Ω i) := actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ)
  let Y (i : ℕ) (X : Ω i) := actualWpHeatPolynomial W hGraph E hE X 1 q/(ns i:ℝ)
  let L := wpRegularizedHeatLimit M θ 1
  obtain ⟨hUI,hU⟩ : (∀ᶠ i in atTop, Integrable (U i) (p i)) ∧
      Tendsto (fun i => ∫ X, ‖U i X-L‖ ∂p i) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using
      actual_wp_regularized_heat_limit_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ.1 hRate 1 (by norm_num)
  have hZI : ∀ᶠ i in atTop, Integrable (Z i) (p i) :=
    (actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ.1 hRate F).1
  have hZ := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ.1 hRate F
  obtain ⟨hYI,hYL⟩ := actual_wp_heat_polynomial_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ.1 hRate 1 one_pos q
  have hN := hn.eventually_ge_atTop 3
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (p i) := by
    filter_upwards [hN] with i hi
    exact positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hY := expectation_tendsto_of_L1 p Y hP hYI _ hYL
  have hLim : Tendsto (fun i => |(∫ X, Z i X ∂p i)-(∫ X, Y i X ∂p i)|) atTop
      (𝓝 |wpCompactSignedLimit M θ F-wpHeatPolynomialLimit M θ 1 q|) := (hZ.sub hY).abs
  apply le_of_tendsto hLim
  filter_upwards [hP,hN,hZI,hYI,hUI,hU.eventually_lt_const one_pos,
    hRate.eventually_le_const (hθ.2.trans_lt (lt_add_one _))] with i hiP hiN hiZ hiY hiU hiErr hiRate
  let _ := hiP
  have hnR : 0<(ns i:ℝ) := by exact_mod_cast (by omega:0<ns i)
  have hErr (X : Ω i) : |Z i X-Y i X| ≤ ε*(‖U i X‖+K) := by
    have he := actual_wp_compact_heat_polynomial_error W hGraph E hE X F 1 ε one_pos hε q hq
    have hd := Complex.re_le_norm (U i X)
    simp only [U,←Complex.ofReal_natCast,Complex.div_ofReal_re] at hd
    have htop : 2*(gs i:ℝ)+(ns i:ℝ) ≤ (2*(b+1)+1)*(ns i:ℝ) := by
      linarith [(div_le_iff₀ hnR).mp hiRate]
    have hTop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htop (show 0≤2*Real.pi by positivity))
      (heatVariationConstant_pos 1).le
    simp only [Z,Y,←sub_div,abs_div,abs_of_pos hnR]
    apply (div_le_iff₀ hnR).mpr
    refine he.trans ?_
    calc
      _ ≤ ε*(‖U i X‖*(ns i:ℝ)+heatVariationConstant 1*(2*Real.pi*((2*(b+1)+1)*(ns i:ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add ((div_le_iff₀ hnR).mp hd) hTop) hε
      _ = _ := by unfold K; ring
  have hNormInt : Integrable (fun X => ‖U i X-L‖) (p i) := (hiU.sub (integrable_const L)).norm
  have hMeanU : (∫ X, ‖U i X‖ ∂p i) ≤ D+1 := by
    have htX (X : Ω i) : ‖U i X‖ ≤ ‖U i X-L‖+‖L‖ := by
      simpa only [sub_add_cancel] using norm_add_le (U i X-L) L
    have ht := integral_mono hiU.norm (hNormInt.add (integrable_const ‖L‖)) htX
    change (∫ X, ‖U i X‖ ∂p i) ≤ (∫ X, ‖U i X-L‖+‖L‖ ∂p i) at ht
    rw [integral_add hNormInt (integrable_const ‖L‖)] at ht
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
    linarith [hD θ hθ]
  rw [←integral_sub hiZ hiY,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  have hInt := integral_mono (hiZ.sub hiY).abs ((hiU.norm.add (integrable_const K)).const_mul ε) hErr
  change (∫ X, |Z i X-Y i X| ∂p i) ≤ (∫ X, ε*(‖U i X‖+K) ∂p i) at hInt
  rw [integral_const_mul,integral_add hiU.norm (integrable_const K)] at hInt
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hInt
  exact hInt.trans (mul_le_mul_of_nonneg_left (add_le_add_left hMeanU K) hε)

include N MI AC in
private theorem wp_heat_polynomial_density_continuousOn (q : ℝ[X]) :
    ContinuousOn (fun θ => wpHeatPolynomialLimit M θ 1 q) (Ici (0:ℝ)) := by
  unfold wpHeatPolynomialLimit
  apply continuousOn_finsetSum
  intro k _
  have hk : 0 < (((1+(k:ℝ)):ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  simpa only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,Function.comp_def] using
    (Complex.continuous_re.comp_continuousOn
      (wp_regularized_heat_density_continuousOn W S M N T MI AC _ hk)).const_mul (q.coeff k)

include N MI AC hGraph E hE in
/-- The original compact-test canonical limits are continuous over
all finite nonnegative densities. -/
theorem wp_compact_signed_density_continuousOn (F : C_c(ℝ≥0,ℝ)) :
    ContinuousOn (fun θ => wpCompactSignedLimit M θ F) (Ici (0:ℝ)) := by
  have hIcc (b : ℝ) (hb : 0≤b) : ContinuousOn (fun θ => wpCompactSignedLimit M θ F) (Icc 0 b) := by
    obtain ⟨B,hB,hErr⟩ := wp_compact_signed_density_weighted_error W hGraph E hE T MI AC S M N b hb
    let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
    have hε (j : ℕ) : 0<ε j := by dsimp [ε]; positivity
    choose q hq using fun j => compact_energy_heat_weighted_polynomial F 1 (ε j) (hε j)
    have hT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hET := hT.mul_const B
    rw [zero_mul] at hET
    have hU : TendstoUniformlyOn (fun j θ => wpHeatPolynomialLimit M θ 1 (q j))
        (fun θ => wpCompactSignedLimit M θ F) atTop (Icc 0 b) := by
      apply Metric.tendstoUniformlyOn_iff.2
      intro δ hδ
      filter_upwards [hET.eventually_lt_const hδ] with j hj θ hθ
      rw [Real.dist_eq]
      exact (hErr θ hθ F (q j) (ε j) (hε j).le (hq j)).trans_lt hj
    apply hU.continuousOn
    exact Frequently.of_forall fun j => (wp_heat_polynomial_density_continuousOn W T MI AC S M N (q j)).mono (fun _ h => h.1)
  intro θ hθ
  have hθ' : 0≤θ := hθ
  have hI := hIcc (θ+1) (by linarith : 0≤θ+1) θ ⟨hθ,by linarith⟩
  unfold ContinuousWithinAt at hI ⊢
  rw [show Icc (0:ℝ) (θ+1) = Ici 0 ∩ Iic (θ+1) from rfl,
    inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show θ<θ+1 by linarith)))] at hI
  exact hI

open WP.Probability

include N MI AC hGraph E hE in
/-- One canonical signed Radon family is vaguely continuous in density;
all its C_c pairings are the actual WP limits of (19.11). -/
theorem exists_wp_signed_radon_vaguely_continuous_family :
    ∃ m : ℝ≥0 → LocallyFiniteSignedRadonMeasure ℝ≥0,
      Continuous[NNReal.instTopologicalSpace,
        (inferInstance : UniformSpace (LocallyFiniteSignedRadonMeasure ℝ≥0)).toTopologicalSpace] m ∧
      ∀ θ F, LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 (m θ) F =
        wpCompactSignedLimit M θ F := by
  have hExist (θ : ℝ≥0) : ∃ σ : LocallyFiniteSignedRadonMeasure ℝ≥0,
      ∀ F : C_c(ℝ≥0,ℝ), LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F =
        wpCompactSignedLimit M θ F := by
    obtain ⟨gs,ns,hn,hR⟩ := exists_cusp_genus_ratio_sequence θ θ.property
    obtain ⟨σ,hσ,-⟩ := actual_wp_exists_unique_signed_radon_limit W hGraph E hE T MI AC S M N gs ns hn θ θ.property hR
    exact ⟨σ,fun F => (hσ F).1⟩
  choose m hm using hExist
  refine ⟨m,?_,hm⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro F
  change Continuous (fun θ => LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 (m θ) F)
  simp_rw [hm]
  exact (wp_compact_signed_density_continuousOn W hGraph E hE T MI AC S M N F).comp_continuous
    continuous_subtype_val (fun θ => θ.property)

end WP.V5.Stage1.RegularizedHeat
