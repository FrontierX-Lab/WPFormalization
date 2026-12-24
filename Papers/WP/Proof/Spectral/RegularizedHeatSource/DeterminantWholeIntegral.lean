import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeSplit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantIntegralMeasurable

/-! The literal whole orbital integral in the proof of Corollary 19.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

private theorem positive_integral_cutoff_tails (f : ℝ → ℝ)
    (hI : IntegrableOn f (Ioi (0:ℝ))) (e T : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hT : Tendsto T atTop atTop) (hT₀ : ∀ k, 0 ≤ T k) :
    Tendsto (fun k => ∫ t in Ioc (0:ℝ) (e k), f t) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ t in Ioi (T k), f t) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hμ : Integrable f μ := hI
  have hAe : ∀ᵐ t : ℝ ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hCut (S : ℕ → Set ℝ) (hSM : ∀ k, MeasurableSet (S k))
      (hS : ∀ k, S k ⊆ Ioi 0) (hEv : ∀ᵐ t : ℝ ∂μ, ∀ᶠ k in atTop, t ∉ S k) :
      Tendsto (fun k => ∫ t in S k, f t) atTop (𝓝 0) := by
    have hEq (k : ℕ) : (∫ t, (S k).indicator f t ∂μ) = ∫ t in S k, f t := by
      rw [integral_indicator (hSM k),Measure.restrict_restrict (hSM k),inter_eq_left.mpr (hS k)]
    simp_rw [←hEq]
    rw [show (0:ℝ) = (∫ _ : ℝ, (0:ℝ) ∂μ) by simp]
    apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    · exact fun k => hμ.aestronglyMeasurable.indicator (hSM k)
    · exact hμ.norm
    · intro k
      exact ae_of_all _ (fun t => by
        by_cases ht : t ∈ S k
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht]
          simpa only [norm_zero] using norm_nonneg (f t))
    · filter_upwards [hEv] with t ht
      apply tendsto_const_nhds.congr'
      exact ht.mono (fun k hk => (indicator_of_notMem hk _).symm)
  constructor
  · apply hCut (fun k => Ioc 0 (e k)) (fun _ => measurableSet_Ioc) (fun _ => Ioc_subset_Ioi_self)
    filter_upwards [hAe] with t ht
    have ht' : 0 < t := ht
    exact (he.eventually_lt_const ht').mono (fun k hk hmem => hk.not_ge hmem.2)
  · apply hCut (fun k => Ioi (T k)) (fun _ => measurableSet_Ioi) (fun k => Ioi_subset_Ioi (hT₀ k))
    exact ae_of_all _ (fun t => (hT.eventually_ge_atTop t).mono (fun k hk hmem => hmem.not_ge hk))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H Top) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include E hE S RH MI N in
/-- The literal zero-subtracted whole orbital integral, on the same WP
surface, converges in mean absolute value to the actual limit `Iθ`. -/
theorem actual_wp_whole_orbital_integral_L1
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
      actualWpOrbitalHeatIntegral W X/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      |actualWpOrbitalHeatIntegral W X/(ns i:ℝ)-wpOrbitalHeatLimitIntegral M θ|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let α := θ+1
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨Cs,hCs,Ns,hNs,hSmall⟩ := actual_wp_orbital_heat_small_time_with_time_integrability
    Top A AC B W MI Slices M N α⁻¹ (inv_pos.mpr hα)
  obtain ⟨Cl,hCl,Nl,hNl,hLarge⟩ := actual_wp_orbital_heat_large_time_with_time_integrability
    Top A AC B W hGraph E hE S RH MI Slices M N α hα
  have hThetaC := wp_orbital_heat_limit_time_continuousOn W Top MI AC Slices M N hGraph E hE θ hθ
  have hThetaP (t : ℝ) (ht : 0 < t) : 0 ≤ wpOrbitalHeatLimit M θ t :=
    (wp_orbital_heat_limit_strictly_positive Top A AC B W MI Slices M N θ t hθ ht).le
  have hThetaI := (wp_orbital_heat_limit_integral_finite_continuous
    Top A AC B W hGraph E hE S RH MI Slices M N).1 θ hθ
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let m (t : ℝ) := wpOrbitalHeatLimit M θ t/t
  let I := wpOrbitalHeatLimitIntegral M θ
  let J (i : ℕ) (X : Ω i) := actualWpOrbitalHeatIntegral W X/(ns i:ℝ)
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  let T (k : ℕ) := (k:ℝ)+2
  have hε₀ (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₁ (k : ℕ) : ε k ≤ 1 := by
    dsimp [ε]
    exact div_le_one (by positivity) |>.2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hT₂ (k : ℕ) : 2 ≤ T k := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hεT (k : ℕ) : ε k ≤ T k := (hε₁ k).trans (by linarith [hT₂ k])
  have heLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hTLim : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (fun k : ℕ => show (k:ℝ) ≤ T k by dsimp [T]; linarith)
    exact tendsto_natCast_atTop_atTop
  let d (k i : ℕ) (X : Ω i) :=
    ∫ t in Icc (ε k) (T k), |(actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)-wpOrbitalHeatLimit M θ t|/t
  let lo (k i : ℕ) (X : Ω i) :=
    ∫ t in Ioc (0:ℝ) (ε k), (actualWpFullHeatOrbital W X (t:ℂ)).re/((ns i:ℝ)*t)
  let hi (k i : ℕ) (X : Ω i) :=
    ∫ t in Ioi (T k), ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((ns i:ℝ)*t)
  let lower (k : ℕ) := ∫ t in Ioc (0:ℝ) (ε k), m t
  let upper (k : ℕ) := ∫ t in Ioi (T k), m t
  let correction (k : ℕ) := ∫ t in Ioc (1:ℝ) (T k), 1/t
  let budget (k : ℕ) := Cs*Real.sqrt (ε k)+Cl/Real.sqrt (T k)+lower k+upper k
  let rem (k i : ℕ) := (∫ X, d k i X ∂μ i)+correction k/(ns i:ℝ)
  have hCut := positive_integral_cutoff_tails m hThetaI ε T heLim hTLim (fun k => by linarith [hT₂ k])
  have hBudget : Tendsto budget atTop (𝓝 0) := by
    have hLo := ((Real.continuous_sqrt.continuousAt.tendsto.comp heLim).const_mul Cs)
    rw [Real.sqrt_zero,mul_zero] at hLo
    have hHi : Tendsto (fun k => Cl/Real.sqrt (T k)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp hTLim).const_div_atTop Cl
    simpa only [budget,lower,upper,Function.comp_apply,zero_add,add_zero] using ((hLo.add hHi).add hCut.1).add hCut.2
  have hCompact (k : ℕ) := actual_wp_orbital_heat_compact_integral_L1 W hGraph E hE
    Top MI AC Slices M N gs ns hn θ hθ hRate (ε k) (T k) (hε₀ k) (hεT k)
  have hRem (k : ℕ) : Tendsto (rem k) atTop (𝓝 0) := by
    have hc : Tendsto (fun i => correction k/(ns i:ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop _
    simpa only [zero_add] using (hCompact k).2.add hc
  have hW : ∀ᶠ i in atTop, (gs i:ℝ)/(ns i:ℝ) ≤ α :=
    hRate.eventually_le_const (by dsimp [α]; linarith)
  have hEst (k : ℕ) : ∀ᶠ i in atTop,
      Integrable (fun X => |J i X-I|) (μ i) ∧
      (∫ X, |J i X-I| ∂μ i) ≤ budget k+rem k i := by
    filter_upwards [hW,hn.eventually_ge_atTop Ns,hn.eventually_ge_atTop Nl,(hCompact k).1]
      with i hW hNS hNL hd
    have hn₃ : 3 ≤ ns i := hNs.trans hNS
    have hn' : 0 < ns i := by omega
    have hnR : 0 < (ns i:ℝ) := by exact_mod_cast hn'
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ hs (by omega)
    have hD := (div_le_iff₀ hnR).mp hW
    have hD' : α⁻¹*(gs i:ℝ) ≤ (ns i:ℝ) := by
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ hα).mpr (by simpa only [mul_comm] using hD)
    have hS := (hSmall (gs i) (ns i) hNS hD').2
    have hL := (hLarge (gs i) (ns i) hNL hD).2
    have hLoI : Integrable (lo k i) (μ i) := (hS (ε k) (hε₀ k) (hε₁ k)).2.1
    have hHiI : Integrable (hi k i) (μ i) := (hL (T k) (hT₂ k)).2.1
    have hDI : Integrable (d k i) (μ i) := hd
    let C := lower k+upper k+correction k/(ns i:ℝ)
    let maj (X : Ω i) := lo k i X + d k i X + hi k i X + C
    have hMaj : Integrable maj (μ i) := ((hLoI.add hDI).add hHiI).add (integrable_const _)
    have hQ : ∀ᵐ X : Ω i ∂μ i, |J i X-I| ≤ maj X := by
      filter_upwards [(hS 1 one_pos le_rfl).1,(hL (T k) (hT₂ k)).1] with X hlo hhi
      have hB := actual_wp_orbital_integral_error_bound W M X hn' θ (ε k) (T k) (hε₀ k)
        (hε₁ k) (hT₂ k) hThetaC hThetaP hThetaI hlo hhi
      change |J i X-I| ≤ lo k i X+lower k+d k i X+hi k i X+upper k+correction k/(ns i:ℝ) at hB
      exact hB.trans_eq (by dsimp [maj,C]; ring)
    have hJ : Integrable (fun X => |J i X-I|) (μ i) := by
      have hM := actual_wp_orbital_heat_integral_measurable W Top AC (g:=gs i) (n:=ns i)
      have hh : Measurable (fun X : Ω i => |J i X-I|) :=
        (((hM.div_const _).sub measurable_const).abs)
      apply hMaj.mono' hh.aestronglyMeasurable
      exact hQ.mono (fun X h => by
        change ‖|J i X-I|‖ ≤ maj X
        rw [Real.norm_eq_abs,abs_abs]
        exact h)
    refine ⟨hJ,(integral_mono_ae hJ hMaj hQ).trans ?_⟩
    have hSum : (∫ X, maj X ∂μ i) =
        (∫ X, lo k i X ∂μ i)+(∫ X, d k i X ∂μ i)+(∫ X, hi k i X ∂μ i)+C := by
      have h1 : (∫ X : Ω i, lo k i X + d k i X + hi k i X + C ∂μ i) =
          (∫ X, lo k i X + d k i X + hi k i X ∂μ i) + (∫ _ : Ω i, C ∂μ i) := by
        simpa only [Pi.add_apply] using
          (integral_add ((hLoI.add hDI).add hHiI) (integrable_const C))
      have h2 : (∫ X : Ω i, lo k i X + d k i X + hi k i X ∂μ i) =
          (∫ X, lo k i X + d k i X ∂μ i) + (∫ X, hi k i X ∂μ i) := by
        simpa only [Pi.add_apply] using (integral_add (hLoI.add hDI) hHiI)
      change (∫ X : Ω i, lo k i X + d k i X + hi k i X + C ∂μ i) = _
      rw [h1,h2,integral_add hLoI hDI,integral_const]
      simp
      rfl
    have hSmallE : (∫ X, lo k i X ∂μ i) ≤ Cs*Real.sqrt (ε k) := (hS (ε k) (hε₀ k) (hε₁ k)).2.2
    have hLargeE : (∫ X, hi k i X ∂μ i) ≤ Cl/Real.sqrt (T k) := (hL (T k) (hT₂ k)).2.2
    rw [hSum]
    dsimp only [budget,rem,C]
    linarith only [hSmallE,hLargeE]
  refine ⟨?_,?_⟩
  · filter_upwards [hEst 0,hn.eventually_ge_atTop 3] with i h hni
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
    have hM : Measurable (fun X : Ω i => J i X-I) :=
      ((actual_wp_orbital_heat_integral_measurable W Top AC
        (g:=gs i) (n:=ns i)).div_const _).sub measurable_const
    have hj : Integrable (fun X => J i X-I) (μ i) :=
      h.1.mono' hM.aestronglyMeasurable (ae_of_all _ (fun X => le_of_eq (Real.norm_eq_abs (J i X-I))))
    have h := hj.add (integrable_const I)
    exact h.congr (ae_of_all _ (fun X => sub_add_cancel (J i X) I))
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨k,hk⟩ := (hBudget.eventually_lt_const (half_pos hδ)).exists
    filter_upwards [hEst k,(hRem k).eventually_lt_const (half_pos hδ)] with i h hδ'
    change dist (∫ X, |J i X-I| ∂μ i) 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    linarith only [h.2,hk,hδ']

end WP.V5.Stage1.RegularizedHeat
