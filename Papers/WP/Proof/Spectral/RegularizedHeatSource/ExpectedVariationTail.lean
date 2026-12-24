import Papers.WP.Proof.Spectral.RegularizedHeatSource.IntrinsicVariationTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedCompactWpL1
import Papers.WP.Proof.Probability.MeasurableSignedVariation
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.LowSpectrum
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount

/-! Borel recovery of the weighted signed evaluations and their intrinsic
variation, including the closed energy tail of (V.13). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.ResidualVariation
open WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.NegativeRepresentative WP.V5.Stage1.RegularizedHeat.WeightedJordan
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

theorem weightedMeasure_real_set (μ : Measure ℝ≥0) (t : ℝ)
    (hμ : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ)
    (B : Set ℝ≥0) (hB : MeasurableSet B) :
    (weightedMeasure μ t).real B = ∫ x in B, Real.exp (-t*(x:ℝ)) ∂μ := by
  rw [Measure.real,weightedMeasure,withDensity_apply _ hB,
    ←ofReal_integral_eq_lintegral_ofReal hμ.integrableOn (ae_of_all _ (fun x => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => (Real.exp_pos _).le))]

def prefixTaper (t : ℝ) (B : ℝ≥0) (k : ℕ) : CompactlySupportedContinuousMap ℝ≥0 ℝ := by
  let f (x : ℝ≥0) : ℝ := Real.exp (-t*(x:ℝ))*min 1 (max 0 (1+((k:ℝ)+1)*((B:ℝ)-(x:ℝ))))
  refine ⟨⟨f,?_⟩,?_⟩
  · dsimp [f]
    fun_prop
  · have hsub : Function.support f ⊆ Icc 0 (B+1) := by
      intro x hx
      refine ⟨zero_le,?_⟩
      by_contra! hlt
      have hh : (B:ℝ)+1 < (x:ℝ) := by exact_mod_cast hlt
      have hk : (1:ℝ) ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have hm : ((k:ℝ)+1)*((B:ℝ)-(x:ℝ)) ≤ -1 := by
        have hdiff : (B:ℝ)-(x:ℝ) ≤ -1 := by linarith
        calc
          _ ≤ ((k:ℝ)+1)*(-1) := mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ ≤ _ := by linarith
      apply hx
      have hz : 1+((k:ℝ)+1)*((B:ℝ)-(x:ℝ)) ≤ 0 := by linarith
      simp only [f,max_eq_left hz,min_eq_right zero_le_one,mul_zero]
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)

theorem prefixTaper_value (t : ℝ) (B : ℝ≥0) (k : ℕ) (x : ℝ≥0) :
    prefixTaper t B k x = Real.exp (-t*(x:ℝ))*min 1 (max 0 (1+((k:ℝ)+1)*((B:ℝ)-(x:ℝ)))) := rfl

private theorem prefixTaper_integral_limit (μ : Measure ℝ≥0) (t : ℝ)
    (hμ : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ) (B : ℝ≥0) :
    Tendsto (fun k => ∫ x, prefixTaper t B k x ∂μ) atTop
      (𝓝 (∫ x in Iic B, Real.exp (-t*(x:ℝ)) ∂μ)) := by
  rw [←integral_indicator measurableSet_Iic]
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ)))
  · intro k
    exact (prefixTaper t B k).continuous.measurable.aestronglyMeasurable
  · exact hμ
  · intro k
    apply ae_of_all
    intro x
    rw [prefixTaper_value,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (le_max_left _ _)))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
  · apply ae_of_all
    intro x
    by_cases hx : x ≤ B
    · have hh : 0 ≤ (B:ℝ)-(x:ℝ) := sub_nonneg.mpr hx
      have hconst (k : ℕ) : prefixTaper t B k x = Real.exp (-t*(x:ℝ)) := by
        have hprod := mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) hh
        have hge : (1:ℝ) ≤ 1+((k:ℝ)+1)*((B:ℝ)-(x:ℝ)) := by linarith
        rw [prefixTaper_value,min_eq_left (hge.trans (le_max_right _ _)),mul_one]
      simpa only [hconst,Set.indicator_of_mem (show x ∈ Iic B from hx)] using
        (tendsto_const_nhds (x:=Real.exp (-t*(x:ℝ))) (f:=atTop))
    · have hpos : 0 < (x:ℝ)-(B:ℝ) := sub_pos.mpr (lt_of_not_ge hx)
      obtain ⟨N,hN⟩ := exists_nat_ge (1/((x:ℝ)-(B:ℝ)))
      have he : ∀ᶠ k : ℕ in atTop, prefixTaper t B k x = 0 := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hkR : (N:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
        have hh := (div_le_iff₀ hpos).mp (hN.trans (hkR.trans (by linarith : (k:ℝ) ≤ (k:ℝ)+1)))
        have hzero : 1+((k:ℝ)+1)*((B:ℝ)-(x:ℝ)) ≤ 0 := by nlinarith
        rw [prefixTaper_value,max_eq_left hzero,min_eq_right zero_le_one,mul_zero]
      rw [Set.indicator_of_notMem (show x ∉ Iic B from hx)]
      exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

private theorem source_weighted_prefix_limit {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) (B : ℝ≥0) :
    Tendsto (fun k => actualWpCompactSigned W hGraph E hE X (prefixTaper t B k)) atTop
      (𝓝 (actualWpWeightedSigned W hGraph E hE X t ht (Iic B))) := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hh := actualNNReal_heat_integrable l.group C e hg he hf (t:ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ.1.toMeasure := by
      simpa only [real_heat_norm] using hh.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ.2.toMeasure := by
      simpa only [real_heat_norm] using hh.2.norm
    simp only [actualWpCompactSigned,actualWpWeightedSigned,dite_eq_left hs]
    change Tendsto (fun k => (∫ x, prefixTaper t B k x ∂μ.1.toMeasure) -
      (∫ x, prefixTaper t B k x ∂μ.2.toMeasure)) atTop (𝓝 (weightedSigned μ t hp hn (Iic B)))
    let _ := weightedMeasure_finite μ.1.toMeasure t hp
    let _ := weightedMeasure_finite μ.2.toMeasure t hn
    rw [weightedSigned,Measure.toSignedMeasure_sub_apply measurableSet_Iic,
      weightedMeasure_real_set _ _ hp _ measurableSet_Iic,weightedMeasure_real_set _ _ hn _ measurableSet_Iic]
    exact (prefixTaper_integral_limit _ t hp B).sub (prefixTaper_integral_limit _ t hn B)
  · simp only [actualWpWeightedSigned,actualWpCompactSigned,dite_eq_right hs,zero_apply]
    exact tendsto_const_nhds

/-- The actual exponentially weighted signed measure is Borel on every
fixed Borel energy set. No Borel parametrization of scattering is needed. -/
theorem actual_wp_weighted_signed_eval_measurable
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    {g n : ℕ} (t : ℝ) (ht : 0 < t) (B : Set ℝ≥0) (hB : MeasurableSet B) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpWeightedSigned W hGraph E hE X t ht B) := by
  let s (X : G.Moduli g n (fun _ => 0)) := actualWpWeightedSigned W hGraph E hE X t ht
  have hPrefix (B : ℝ≥0) : Measurable (fun X => s X (Iic B)) := by
    refine measurable_of_tendsto_metrizable
      (fun k => actual_wp_compact_signed_measurable W hGraph E hE T AC (prefixTaper t B k)) ?_
    exact tendsto_pi_nhds.mpr (fun X => source_weighted_prefix_limit W hGraph E hE X t ht B)
  have hUniv : Measurable (fun X => s X univ) := by
    refine measurable_of_tendsto_metrizable (fun k => hPrefix (k:ℝ≥0)) ?_
    apply tendsto_pi_nhds.mpr
    intro X
    have hI : (⋃ k : ℕ, Iic (k:ℝ≥0)) = univ := by
      ext x
      simp only [mem_univ,mem_iUnion,mem_Iic,iff_true]
      exact exists_nat_ge x
    rw [←hI]
    exact (s X).tendsto_vectorMeasure_iUnion_atTop_nat
      (fun _ _ h => Iic_subset_Iic.mpr (Nat.cast_le.mpr h)) (fun _ => measurableSet_Iic)
  apply WP.Probability.measurable_signed_eval_of_isPiSystem s (range (Iic : ℝ≥0 → Set ℝ≥0))
    (by rw [BorelSpace.measurable_eq (α:=ℝ≥0),borel_eq_generateFrom_Iic]) isPiSystem_Iic hUniv _ B hB
  rintro _ ⟨b,rfl⟩
  exact hPrefix b

/-- The actual intrinsic variation tail is a Borel random variable,
including a possible atom at the closed lower endpoint. -/
theorem actual_wp_intrinsic_variation_tail_measurable
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    {g n : ℕ} (t : ℝ) (ht : 0 < t) (B : ℝ≥0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpVariationHeatTail W hGraph E hE X t B) := by
  have hM := WP.Probability.measurable_signed_totalVariation_real
    (fun X : G.Moduli g n (fun _ => 0) => actualWpWeightedSigned W hGraph E hE X t ht)
      (actual_wp_weighted_signed_eval_measurable W hGraph E hE T AC t ht) (Ici B) measurableSet_Ici
  convert hM.div_const (n:ℝ) using 1
  funext X
  rw [actualWpVariationHeatTail,actual_wp_weighted_signed_totalVariation W hGraph E hE X t ht,
    weightedMeasure_real_set _ _ (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht).1 _ measurableSet_Ici]

/-- Literal expected exponential intrinsic absolute variation tail (V.13),
with eventual WP integrability and one constant uniform in all thresholds. -/
theorem actual_wp_expected_intrinsic_variation_tail
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ B : ℝ≥0,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpVariationHeatTail W hGraph E hE X t B) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0), actualWpVariationHeatTail W hGraph E hE X t B
        ∂wpProbability G (gs i) (ns i)) ≤ C*Real.exp (-t*(B:ℝ)/2) := by
  obtain ⟨C,hC,hEnv⟩ := actual_wp_intrinsic_variation_tail_envelope W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hEnv] with i hi B
  obtain ⟨f,hf,hf0,hfC,hfB⟩ := hi
  let q := wpProbability G (gs i) (ns i)
  let a := Real.exp (-t*(B:ℝ)/2)
  have hI : Integrable (fun X => actualWpVariationHeatTail W hGraph E hE X t B) q := by
    apply (hf.const_mul a).mono' (actual_wp_intrinsic_variation_tail_measurable W hGraph E hE T AC t ht B).aestronglyMeasurable
    exact ae_of_all _ (fun X => by
      change ‖actualWpVariationHeatTail W hGraph E hE X t B‖ ≤ a*f X
      rw [Real.norm_eq_abs,abs_of_nonneg (actual_wp_intrinsic_variation_tail_pointwise W hGraph E hE X t ht B).1]
      exact hfB X B)
  refine ⟨hI,?_⟩
  have hle := integral_mono hI (hf.const_mul a) (fun X => hfB X B)
  rw [integral_const_mul] at hle
  exact hle.trans (by rw [mul_comm C a]; exact mul_le_mul_of_nonneg_left hfC (Real.exp_pos _).le)

/-- The actual real-weighted regularized signed spectrum has the exact
constant atom and the positive discrete heat on the initial interval. -/
theorem actual_wp_weighted_signed_low_prefix {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0 < t)
    (d : ℝ≥0) (hd : (d:ℝ) ≤ 1/8) :
    actualWpWeightedSigned W hGraph E hE X t ht (Iic d) =
      1 + ∫ e in {e | e.val ≤ (d:ℝ)}, Real.exp (-t*e.val)
        ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) := by
  let L := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  have hArea := source_lift_finite_area (A.model g n X).surface (hc g n X) L
  let ν := ActualOperator.lowEnergyMeasure L.group (hGraph g n hs X)
  let energy (e : ActualOperator.LowEnergy) : ℝ≥0 := ⟨e.val,e.property.1⟩
  have hEnergyMeas : Measurable energy := measurable_subtype_coe.subtype_mk
  have hEnergy (e : ActualOperator.LowEnergy) : Real.toNNReal e.val = energy e := by
    exact Subtype.ext (Real.coe_toNNReal _ e.property.1)
  let μ := ν.map energy
  let : IsFiniteMeasure ν := by
    constructor
    rw [show (univ : Set ActualOperator.LowEnergy) = {e | e.val ≤ 1} by
      ext e
      exact ⟨fun _ => e.property.2.le.trans (by norm_num),fun _ => mem_univ _⟩]
    rw [show ν = ActualOperator.lowEnergyMeasure L.group (hGraph g n hs X) from rfl,
      WP.V5.Stage1.CriticalMatching.actualLowMeasure_window_eq_finrank]
    exact ENNReal.natCast_lt_top _
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν energy
  let K (x : ℝ≥0) := Real.exp (-t*(x:ℝ))
  have hKm : Continuous K := by dsimp [K]; fun_prop
  have hKi : Integrable K μ := by
    apply (integrable_const (1:ℝ)).mono' hKm.measurable.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) x.property)
  have hSelect :
      (∫ x in Iic d, K x ∂μ) =
        ∫ e in {e | e.val ≤ (d:ℝ)}, Real.exp (-t*e.val) ∂ν :=
    setIntegral_map measurableSet_Iic hKm.measurable.aestronglyMeasurable hEnergyMeas.aemeasurable
  have hShift : Tendsto (fun k : ℕ => k+8) atTop atTop := tendsto_add_atTop_nat 8
  have hSpec := (source_weighted_prefix_limit W hGraph E hE X t ht d).comp hShift
  have hPos : Tendsto (fun k : ℕ => 1 + ∫ x, prefixTaper t d (k+8) x ∂μ) atTop
      (𝓝 (1 + ∫ x in Iic d, K x ∂μ)) :=
    tendsto_const_nhds.add ((prefixTaper_integral_limit μ t hKi d).comp hShift)
  have hEq (k : ℕ) :
      actualWpCompactSigned W hGraph E hE X (prefixTaper t d (k+8)) =
        1 + ∫ x, prefixTaper t d (k+8) x ∂μ := by
    let F := prefixTaper t d (k+8)
    have hF (x : ℝ≥0) (hx : 1/4 ≤ (x:ℝ)) : F x = 0 := by
      have hdx : (d:ℝ)-(x:ℝ) ≤ -(1/8) := by linarith
      have hfac : (8:ℝ)+1 ≤ ((k+8:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hprod := mul_le_mul_of_nonneg_left hdx (show 0 ≤ ((k+8:ℕ):ℝ)+1 by positivity)
      have hA : ((k+8:ℕ):ℝ)+1 ≥ 9 := by linarith
      have hzero : 1 + (((k+8:ℕ):ℝ)+1)*((d:ℝ)-(x:ℝ)) ≤ 0 := by linarith
      change prefixTaper t d (k+8) x = 0
      rw [prefixTaper_value,max_eq_left hzero,min_eq_right zero_le_one,mul_zero]
    have hF₀ : F 0 = 1 := by
      have h : (1:ℝ) ≤ 1 + (((k+8:ℕ):ℝ)+1)*((d:ℝ)-((0:ℝ≥0):ℝ)) := by
        rw [NNReal.coe_zero,sub_zero]
        exact le_add_of_nonneg_right (by positivity)
      change prefixTaper t d (k+8) 0 = 1
      rw [prefixTaper_value,min_eq_left (h.trans (le_max_right _ _))]
      simp
    rw [actualWpCompactSigned,dite_eq_left hs]
    change ((∫ x : ℝ≥0, F x ∂actualPositiveEnergyMeasure L.group C (E g n hs X)
      (hGraph g n hs X)) - (∫ x : ℝ≥0, F x ∂actualNegativeEnergyMeasure L.group C (E g n hs X))) = _
    rw [actual_signed_regularized_below_quarter L.group (hGraph g n hs X)
      C (E g n hs X) (hE g n hs X) hArea F hF, hF₀]
    rw [show (∫ x, F x ∂μ) = ∫ e, F (energy e) ∂ν from
      integral_map hEnergyMeas.aemeasurable F.continuous.aestronglyMeasurable]
    simp only [hEnergy]
    rfl
  rw [←hSelect]
  exact tendsto_nhds_unique hSpec (hPos.congr (fun k => (hEq k).symm))

/-- The high-energy signed heat after removal of the genuine zero
eigenvalue is bounded by the same intrinsic variation as (V.13). -/
theorem actual_wp_orbital_heat_sub_one_bound {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0 < t)
    (d : ℝ≥0) (hd : (d:ℝ) ≤ 1/8) :
    ‖actualWpFullHeatOrbital W X (t:ℂ) - 1‖ ≤
      (∫ e in {e | e.val ≤ (d:ℝ)}, Real.exp (-t*e.val)
        ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)) +
      (∫ x in Ici d, Real.exp (-t*(x:ℝ)) ∂actualWpIntrinsicVariation W hGraph E hE X) +
      (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))) * ‖hyperbolicPlaneHeatDensity (t:ℂ)‖ := by
  let σ := actualWpWeightedSigned W hGraph E hE X t ht
  let L := sourceLift W g n hs X
  let ν := ActualOperator.lowEnergyMeasure L.group (hGraph g n hs X)
  let low := ∫ e in {e | e.val ≤ (d:ℝ)}, Real.exp (-t*e.val) ∂ν
  let μ := actualWpIntrinsicVariation W hGraph E hE X
  let Q := ∫ x in Ici d, Real.exp (-t*(x:ℝ)) ∂μ
  let A₀ := 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))
  have hA₀ : 0 ≤ A₀ := by
    have hgn : (2:ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by positivity) (by linarith)
  have hUniv : (σ univ : ℂ) = actualWpRegularizedHeat W hGraph E hE X (t:ℂ) := by
    let C := (literalCuspData W hGraph).atlas g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) L
    let p := actualNNRealPair L.group C (E g n hs X) (hGraph g n hs X) (hE g n hs X) hf
    have hh := actualNNReal_heat_integrable L.group C (E g n hs X) (hGraph g n hs X)
      (hE g n hs X) hf (t:ℂ) (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) p.1.toMeasure := by
      simpa only [real_heat_norm] using hh.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) p.2.toMeasure := by
      simpa only [real_heat_norm] using hh.2.norm
    simp only [σ,actualWpWeightedSigned,actualWpRegularizedHeat,dite_eq_left hs]
    change ((weightedSigned p t hp hn univ : ℝ) : ℂ) =
      ((∫ x : ℝ≥0, heatTest (t:ℂ) x ∂p.1.toMeasure) -
        (∫ x : ℝ≥0, heatTest (t:ℂ) x ∂p.2.toMeasure))
    let _ := weightedMeasure_finite p.1.toMeasure t hp
    let _ := weightedMeasure_finite p.2.toMeasure t hn
    rw [weightedSigned,Measure.toSignedMeasure_sub_apply MeasurableSet.univ,
      weightedMeasure_real_set _ _ hp _ MeasurableSet.univ,weightedMeasure_real_set _ _ hn _ MeasurableSet.univ]
    simp only [setIntegral_univ,heatTest_ofReal,integral_complex_ofReal,Complex.ofReal_sub]
  have hLow : σ (Iic d) = 1 + low :=
    actual_wp_weighted_signed_low_prefix W hGraph E hE hs X t ht d hd
  have hComplement : σ (Ioi d) = σ univ - σ (Iic d) := by
    rw [←compl_Iic]
    exact VectorMeasure.of_compl measurableSet_Iic
  have hAbs : |σ (Ioi d)| ≤ Q := by
    have hT : σ.totalVariation = weightedMeasure μ t :=
      actual_wp_weighted_signed_totalVariation W hGraph E hE X t ht
    have hInt : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ :=
      (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht).1
    calc
      _ ≤ σ.totalVariation.real (Ioi d) := by
        rw [σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioi, SignedMeasure.totalVariation]
        simp only [Measure.real, Measure.add_apply,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using (abs_sub (σ.toJordanDecomposition.posPart (Ioi d)).toReal (σ.toJordanDecomposition.negPart (Ioi d)).toReal)
      _ ≤ σ.totalVariation.real (Ici d) := measureReal_mono Ioi_subset_Ici_self (measure_ne_top _ _)
      _ = Q := by
        rw [hT,weightedMeasure_real_set _ _ hInt _ measurableSet_Ici]
  have hDecomp :
      actualWpFullHeatOrbital W X (t:ℂ) - 1 =
        ((σ (Ioi d) + low : ℝ):ℂ) - (A₀:ℂ) * hyperbolicPlaneHeatDensity (t:ℂ) := by
    rw [hComplement,hLow,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_add,hUniv,
      actual_wp_regularized_heat_identity W hGraph E hE hs X (t:ℂ)
        (by simpa only [Complex.ofReal_re] using ht)]
    simp only [Complex.ofReal_one,A₀]
    ring
  have hLowNonneg : 0 ≤ low := integral_nonneg (fun _ => (Real.exp_pos _).le)
  change ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖ ≤ low+Q+A₀*‖hyperbolicPlaneHeatDensity (t:ℂ)‖
  rw [hDecomp]
  calc
    _ ≤ ‖((σ (Ioi d) + low : ℝ):ℂ)‖ + ‖(A₀:ℂ) * hyperbolicPlaneHeatDensity (t:ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ low + Q + A₀*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hA₀]
      gcongr
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hLowNonneg]; linarith)

end WP.V5.Stage1.RegularizedHeat
