import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTime
import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Mathlib.MeasureTheory.Integral.Prod

/-! Compact real-time orbital convergence in the normalization of Appendix V.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (hGraph : SourceGraphCertificates W) (E : SourceEisensteinFamily W hGraph)
  (hE : SourceEisensteinIdentification W hGraph E)
  (Top : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A Top) (S : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource S M)

include hGraph E hE MI AC N in
/-- The exact compact-time estimate (19.13) with the plane term removed
dominates the actual real orbital errors by a WP-integrable envelope whose
mean tends to zero. -/
theorem actual_wp_orbital_heat_compact_error_envelope
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
    (ε τ : ℝ) (hε : 0 < ε) :
    ∃ err : ∀ i, G.Moduli (gs i) (ns i) (fun _=>0) → ℝ,
      (∀ᶠ i in atTop,
        Integrable (err i) (wpProbability G (gs i) (ns i)) ∧
        ∀ X : G.Moduli (gs i) (ns i) (fun _=>0), ∀ t ∈ Icc ε τ,
          |(actualWpFullHeatOrbital W X (t:ℂ)).re / (ns i:ℝ) -
            wpOrbitalHeatLimit M θ t| ≤ err i X) ∧
      Tendsto (fun i => ∫ X, err i X ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let K := ((↑) : ℝ → ℂ) '' Icc ε τ
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKre (z : ℂ) (hz : z ∈ K) : 0 < z.re := by
    obtain ⟨t,ht,rfl⟩ := hz
    simpa only [Complex.ofReal_re] using hε.trans_le ht.1
  obtain ⟨hCont,hInt,hLim⟩ := actual_wp_regularized_heat_compact_L1 W hGraph E hE Top MI AC S M N
    gs ns hn θ hθ hRate K hK hKre
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let Q (i : ℕ) (X : Ω i) := sSup ((fun z => dist (actualWpRegularizedHeat W hGraph E hE X z / (ns i:ℂ))
    (wpRegularizedHeatLimit M θ z)) '' K)
  let area (i : ℕ) := 2*Real.pi*(2*(gs i:ℝ)-2+(ns i:ℝ))/(ns i:ℝ)
  let aθ := 2*Real.pi*(1+2*θ)
  let C := (1/(4*Real.pi))*Real.exp (-ε/4)*
    (∫ r : ℝ, ‖(r:ℂ)*Complex.exp (-(ε:ℂ)*(r:ℂ)^2)‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let err (i : ℕ) (X : Ω i) := Q i X + |area i-aθ| * C
  have hArea : Tendsto area atTop (𝓝 aθ) := by
    have hN : Tendsto (fun i => 2/(ns i:ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop 2
    have hT : Tendsto (fun i => 2*Real.pi*(1+2*((gs i:ℝ)/(ns i:ℝ))-2/(ns i:ℝ))) atTop
        (𝓝 aθ) := by
      simpa only [aθ,sub_zero] using (((hRate.const_mul 2).const_add 1).sub hN).const_mul (2*Real.pi)
    apply hT.congr'
    filter_upwards [hn.eventually_ge_atTop 3] with i hi
    have hni : (ns i:ℝ) ≠ 0 := by exact_mod_cast (show ns i ≠ 0 by omega)
    dsimp only [area]
    field_simp
    ring
  refine ⟨err,?_,?_⟩
  · filter_upwards [hInt,hn.eventually_ge_atTop 3] with i hQi hni
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
    refine ⟨hQi.add (integrable_const _),fun X t ht => ?_⟩
    have htC : 0 < (t:ℂ).re := by
      simp only [Complex.ofReal_re]
      exact hε.trans_le ht.1
    have htK : (t:ℂ) ∈ K := mem_image_of_mem _ ht
    let f (z : ℂ) := actualWpRegularizedHeat W hGraph E hE X z/(ns i:ℂ)
    let L := wpRegularizedHeatLimit M θ
    have hBdd : BddAbove ((fun z => dist (f z) (L z)) '' K) := by
      apply (hK.image_of_continuousOn ?_).bddAbove
      simp_rw [dist_eq_norm]
      exact ((((actual_wp_regularized_heat_analyticOnNhd W hGraph E hE X).continuousOn.mono hKre).div_const _).sub hCont).norm
    have hQ : ‖f (t:ℂ)-L (t:ℂ)‖ ≤ Q i X := by
      rw [←dist_eq_norm]
      exact le_csSup hBdd (mem_image_of_mem _ htK)
    have hP : ‖hyperbolicPlaneHeatDensity (t:ℂ)‖ ≤ C :=
      hyperbolicPlaneHeatDensity_bound ε hε _ (by simpa only [Complex.ofReal_re] using ht.1)
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    have hnR : (ns i:ℝ) ≠ 0 := by exact_mod_cast (show ns i ≠ 0 by omega)
    have hnC : (ns i:ℂ) ≠ 0 := by exact_mod_cast (show ns i ≠ 0 by omega)
    let k := hyperbolicPlaneHeatDensity (t:ℂ)
    have hO :
        actualWpFullHeatOrbital W X (t:ℂ)/(ns i:ℂ) - (L (t:ℂ)-(aθ:ℂ)*k) =
          (f (t:ℂ)-L (t:ℂ)) - ((area i-aθ:ℝ):ℂ)*k := by
      dsimp only [f]
      rw [actual_wp_regularized_heat_identity W hGraph E hE hs X (t:ℂ) htC]
      dsimp [area,k]
      push_cast
      field_simp
      ring
    change |(actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ) - (L (t:ℂ)-(aθ:ℂ)*k).re| ≤ _
    rw [←Complex.div_ofReal_re,←Complex.sub_re,Complex.ofReal_natCast,hO]
    calc
      _ ≤ ‖(f (t:ℂ)-L (t:ℂ)) - ((area i-aθ:ℝ):ℂ)*k‖ := Complex.abs_re_le_norm _
      _ ≤ ‖f (t:ℂ)-L (t:ℂ)‖ + ‖((area i-aθ:ℝ):ℂ)*k‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add hQ (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
  · have hA : Tendsto (fun i => |area i-aθ| * C) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using ((hArea.sub_const aθ).abs).mul_const C
    have hT := hLim.add hA
    rw [zero_add] at hT
    apply hT.congr'
    filter_upwards [hInt,hn.eventually_ge_atTop 3] with i hQi hni
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
    change (∫ X, Q i X ∂μ i) + |area i-aθ| * C = ∫ X, err i X ∂μ i
    unfold err
    rw [integral_add hQi (integrable_const _),integral_const]
    simp
    rfl

/-- The genuine single-surface orbital heat is continuous in positive real time. -/
theorem actual_wp_orbital_heat_time_continuousOn {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) :
    ContinuousOn (fun t : ℝ => actualWpFullHeatOrbital W X (t:ℂ)) (Ioi 0) := by
  by_cases hs : WP.Stable g n
  · let L := sourceLift W g n hs X
    have hA := actual_full_orbital_heat_analyticOnNhd L.group
      (source_lift_finite_area (A.model g n X).surface (hc g n X) L)
    have hMap : MapsTo ((↑) : ℝ → ℂ) (Ioi 0) {z : ℂ | 0 < z.re} := by
      intro t ht
      change 0 < (t:ℂ).re
      rw [Complex.ofReal_re]
      exact ht
    simpa only [actualWpFullHeatOrbital,dite_eq_left hs,Function.comp_def] using
      hA.continuousOn.comp Complex.continuous_ofReal.continuousOn hMap
  · simp only [actualWpFullHeatOrbital,dite_eq_right hs]
    exact continuousOn_const

include hGraph E hE MI AC N in
/-- The truncated time interval contributes a vanishing WP mean
absolute orbital error, with the original measure `dt/t`. -/
theorem actual_wp_orbital_heat_compact_integral_L1
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
    (ε τ : ℝ) (hε : 0 < ε) (hτ : ε ≤ τ) :
    let D (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _=>0)) :=
      ∫ t in Icc ε τ, |(actualWpFullHeatOrbital W X (t:ℂ)).re / (ns i:ℝ) -
        wpOrbitalHeatLimit M θ t| / t
    (∀ᶠ i in atTop, Integrable (D i) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X, D i X ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨err,hErr,hLim⟩ := actual_wp_orbital_heat_compact_error_envelope W hGraph E hE
    Top MI AC S M N gs ns hn θ hθ hRate ε τ hε
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let π (i : ℕ) := wpProbability G (gs i) (ns i)
  let μ := (volume : Measure ℝ).restrict (Icc ε τ)
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let c (t : ℝ) := max ε t
  have hc₀ (t : ℝ) : 0 < c t := hε.trans_le (le_max_left _ _)
  let Y (i : ℕ) (t : ℝ) (X : Ω i) := (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)
  let L := wpOrbitalHeatLimit M θ
  let d (i : ℕ) (t : ℝ) (X : Ω i) := |Y i (c t) X-L (c t)|/(c t)
  let D (i : ℕ) (X : Ω i) :=
    ∫ t in Icc ε τ, |Y i t X - L t|/t
  have hOn : ∀ᵐ t : ℝ ∂μ, t ∈ Icc ε τ := ae_restrict_mem measurableSet_Icc
  have hEq (i : ℕ) (X : Ω i) : (∫ t, d i t X ∂μ) = D i X := by
    apply integral_congr_ae
    filter_upwards [hOn] with t ht
    simp only [d,c,max_eq_right ht.1]
  have hNon (i : ℕ) (t : ℝ) (X : Ω i) : 0 ≤ d i t X := div_nonneg (abs_nonneg _) (hc₀ t).le
  have hcM : Continuous c := continuous_const.max continuous_id
  have hMap : MapsTo c univ (Ioi (0:ℝ)) := fun t _ => hc₀ t
  have hLc : Continuous (L ∘ c) := by
    rw [←continuousOn_univ]
    exact (wp_orbital_heat_limit_time_continuousOn W Top MI AC S M N hGraph E hE θ hθ).comp
      hcM.continuousOn hMap
  have hMeas (i : ℕ) : Measurable (Function.uncurry (d i)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro X
      have hX : Continuous (fun t => actualWpFullHeatOrbital W X ((c t:ℝ):ℂ)) := by
        rw [←continuousOn_univ]
        exact (actual_wp_orbital_heat_time_continuousOn W X).comp hcM.continuousOn hMap
      have hR : Continuous (fun t => Y i (c t) X) := (Complex.continuous_re.comp hX).div_const _
      exact (hR.sub hLc).abs.div hcM (fun t => (hc₀ t).ne')
    · intro t
      have hR : 0 < (c t:ℂ).re := by simpa only [Complex.ofReal_re] using hc₀ t
      have hX := actual_wp_full_heat_orbital_measurable W Top AC (c t:ℂ) hR (g:=gs i) (n:=ns i)
      exact ((((Complex.continuous_re.measurable.comp hX).div_const _).sub measurable_const).abs).div_const _
  have hDMeas (i : ℕ) : StronglyMeasurable (D i) := by
    have hB : StronglyMeasurable (fun X => ∫ t, d i t X ∂μ) :=
      (hMeas i).stronglyMeasurable.integral_prod_left'
    simpa only [hEq] using hB
  have hDN (i : ℕ) (X : Ω i) : 0 ≤ D i X := by
    rw [←hEq]
    exact integral_nonneg (fun t => hNon i t X)
  let C := μ.real univ / ε
  have hC : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg hε.le
  have hB : ∀ᶠ i in atTop, Integrable (D i) (π i) ∧
      (∫ X, D i X ∂π i) ≤ C*(∫ X, err i X ∂π i) := by
    filter_upwards [hErr] with i hi
    have hD (X : Ω i) : D i X ≤ C*err i X := by
      have hE : 0 ≤ err i X := (abs_nonneg _).trans (hi.2 X ε ⟨le_rfl,hτ⟩)
      have hPoint : ∀ᵐ t : ℝ ∂μ, d i t X ≤ err i X/ε := by
        filter_upwards [hOn] with t ht
        simp only [d,c,max_eq_right ht.1]
        exact (div_le_div_of_nonneg_right (hi.2 X t ht) (hε.trans_le ht.1).le).trans
          (div_le_div_of_nonneg_left hE hε ht.1)
      rw [←hEq]
      have hI : Integrable (fun t => d i t X) μ := by
        have hMx : AEStronglyMeasurable (fun t => d i t X) μ :=
          ((hMeas i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        apply (integrable_const (err i X/ε)).mono' hMx
        exact hPoint.mono (fun t h => by
          change ‖d i t X‖ ≤ err i X/ε
          rw [Real.norm_eq_abs,abs_of_nonneg (hNon i t X)]
          exact h)
      calc
        _ ≤ ∫ _ : ℝ, err i X/ε ∂μ := integral_mono_ae hI (integrable_const _) hPoint
        _ = _ := by rw [integral_const]; simp only [smul_eq_mul,C]; ring
    have hI : Integrable (D i) (π i) :=
      (hi.1.const_mul C).mono' (hDMeas i).aestronglyMeasurable
        (ae_of_all _ (fun X => by rw [Real.norm_eq_abs,abs_of_nonneg (hDN i X)]; exact hD X))
    refine ⟨hI,?_⟩
    refine (integral_mono hI (hi.1.const_mul C) hD).trans_eq ?_
    rw [integral_const_mul]
  have hT : Tendsto (fun i => C*(∫ X, err i X ∂π i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLim.const_mul C
  exact ⟨hB.mono (fun _ h => h.1),
    squeeze_zero' (Eventually.of_forall (fun i => integral_nonneg (hDN i)))
      (hB.mono (fun _ h => h.2)) hT⟩

end WP.V5.Stage1.RegularizedHeat
