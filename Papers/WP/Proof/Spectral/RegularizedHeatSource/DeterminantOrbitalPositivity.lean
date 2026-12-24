import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantPantsMean
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

/-! The strict determinant shift comes from the original short two-cusp
waists on the same full WP orbital series, at every finite density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.RegularizedGeometric SimpleHeat WP.V5.Spectral.InverseShort
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Critical.DisjointPants
open scoped _root_.Topology ENNReal MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B)
  (MI : MirzakhaniIntegration G H Top) (S : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource S M)

private def positiveWaistWindow : Fin 1 → Set ℝ := fun _ => Ioc (1/8) (1/4)

private theorem positiveWaistWindow_sub (i : Fin 1) : positiveWaistWindow i ⊆ Icc 0 (1/4) := by
  rintro x ⟨ha,hb⟩
  exact ⟨by linarith,hb⟩

include Top A AC B W in
private theorem waist_window_pointwise_heat_lower (t : ℝ) (ht : 0<t) :
    ∃ d : ℝ, 0<d ∧ ∀ {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)),
      d*(windowCount Top X (1/4) positiveWaistWindow:ℝ) ≤ (actualWpFullHeatOrbital W X (t:ℂ)).re := by
  classical
  obtain ⟨d,hd,hD⟩ := actual_wp_real_heat_finset_first_repetition_bound W t (1/8) (1/4) ht (by norm_num) (by norm_num)
  refine ⟨d,hd,?_⟩
  intro g n hs X
  let L := sourceLift W g n hs X
  let Γ := L.group
  let hf := source_actual_area_finite W hs X
  let e := ambientPrimitiveClassEquiv A Top AC X L
  let F := (ActualSurface.shortClassesOfFiniteArea Γ hf (1/4)).filter (fun α => 1/8<Classes.length Γ α)
  let Tuple := {γ : OrderedTuple Top (r:=1) X (1/4) // ∀ i, H.length (γ.val.val i) ∈ positiveWaistWindow i}
  let f (γ : Tuple) : F := ⟨e (γ.val.val.val 0),by
    have hγ := γ.property 0
    change 1/8 < H.length (γ.val.val.val 0) ∧ H.length (γ.val.val.val 0)≤1/4 at hγ
    rw [←ambientPrimitiveClassEquiv_length A Top AC X L (γ.val.val.val 0)] at hγ
    exact Finset.mem_filter.mpr
      ⟨(ActualSurface.mem_shortClassesOfFiniteArea Γ hf (1/4) _).mpr hγ.2,hγ.1⟩⟩
  have hfInjective : Function.Injective f := by
    intro γ δ h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    apply e.injective
    exact congrArg Subtype.val h
  have hCard : windowCount Top X (1/4) positiveWaistWindow ≤ F.card := by
    simpa only [Tuple,windowCount,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hfInjective
  have hL (γ : Classes.Primitive Γ) (hγ : γ∈F) : Classes.length Γ γ∈Icc (1/8) (1/4) := by
    obtain ⟨hγ₁,hγ₂⟩ := Finset.mem_filter.mp hγ
    exact ⟨hγ₂.le,(ActualSurface.mem_shortClassesOfFiniteArea Γ hf (1/4) γ).mp hγ₁⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) hd.le).trans (hD hs X F hL)

include Top AC B W MI S M N in
/-- For the exact uncut orbital transform in (19.15), each positive time
has strictly positive mass, including the cusp-dominated density endpoint. -/
theorem wp_orbital_heat_limit_strictly_positive (θ t : ℝ) (hθ : 0≤θ) (ht : 0<t) :
    0 < wpOrbitalHeatLimit M θ t := by
  obtain ⟨gs,ns,c,hc,hn,hRate,hVol⟩ := exists_cusp_genus_ratio_sequence_adjacent_volume G θ hθ
  obtain ⟨d,hd,hD⟩ := waist_window_pointwise_heat_lower Top A AC B W t ht
  let k := d*(c*(3/512))
  have hk : 0<k := by dsimp [k]; positivity
  obtain ⟨hI,hL⟩ := actual_wp_real_orbital_heat_limit_L1 W Top MI AC S M N gs ns hn θ hθ hRate t ht
  have hN := hn.eventually_ge_atTop 3
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [hN] with i hi
    exact positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hMean := expectation_tendsto_of_L1 (fun i => wpProbability G (gs i) (ns i))
    _ hP hI _ hL
  apply hk.trans_le
  apply ge_of_tendsto hMean
  filter_upwards [hN,hI,hVol] with i hni hI hi
  have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  have hnR : 0<(ns i:ℝ) := by exact_mod_cast (by omega : 0<ns i)
  let Q (X : G.Moduli (gs i) (ns i) (fun _=>0)) := windowCount Top X (1/4) positiveWaistWindow
  let Bf (X : G.Moduli (gs i) (ns i) (fun _=>0)) := (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)
  let π := wpProbability G (gs i) (ns i)
  have hCMeas : Measurable (fun X => (Q X:ℝ≥0∞)) :=
    windowCount_measurable Top MI (by omega : 1≤gs i) (by decide : 0<1) (1/4)
      positiveWaistWindow (fun _ => measurableSet_Ioc) positiveWaistWindow_sub
  have hPants := determinant_pants_window_positive_mean Top MI hi.1 (by omega) c hc hi.2
  change ENNReal.ofReal ((c*(3/512))*(ns i:ℝ)) ≤ ∫⁻ X, (Q X:ℝ≥0∞) ∂π at hPants
  have hBf (X) : 0≤Bf X :=
    div_nonneg (actual_wp_full_heat_orbital_real_nonnegative W X t ht).2 hnR.le
  have hLow : ENNReal.ofReal k ≤ ENNReal.ofReal (∫ X, Bf X ∂π) := by
    calc
      _ = ENNReal.ofReal (d/(ns i:ℝ))*ENNReal.ofReal ((c*(3/512))*(ns i:ℝ)) := by
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold k
        field_simp
      _ ≤ ENNReal.ofReal (d/(ns i:ℝ))*(∫⁻ X, (Q X:ℝ≥0∞) ∂π) := by gcongr
      _ = ∫⁻ X, ENNReal.ofReal (d/(ns i:ℝ))*(Q X:ℝ≥0∞) ∂π := (lintegral_const_mul _ hCMeas).symm
      _ ≤ ∫⁻ X, ENNReal.ofReal (Bf X) ∂π := by
        apply lintegral_mono
        intro X
        change ENNReal.ofReal (d/(ns i:ℝ))*(Q X:ℝ≥0∞) ≤ ENNReal.ofReal (Bf X)
        rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hD hs X) hnR.le
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hBf)).symm
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow
  simpa only [ENNReal.toReal_ofReal hk.le,ENNReal.toReal_ofReal (integral_nonneg hBf)] using h

include Top AC B W MI S M N in
/-- Once the endpoint estimates give integrability, the same literal
orbital integral in (19.15) is strictly positive. -/
theorem wp_orbital_heat_limit_integral_strictly_positive
    (θ : ℝ) (hθ : 0≤θ) (hI : IntegrableOn (fun t => wpOrbitalHeatLimit M θ t/t) (Ioi (0:ℝ))) :
    0 < wpOrbitalHeatLimitIntegral M θ := by
  have hp (t : ℝ) (ht : 0<t) : 0 < wpOrbitalHeatLimit M θ t/t :=
    div_pos (wp_orbital_heat_limit_strictly_positive Top A AC B W MI S M N θ t hθ ht) ht
  unfold wpOrbitalHeatLimitIntegral
  have hAe : ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0), t ∈ Ioi (0:ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hAe.mono (fun t ht => (hp t ht).le)) hI,
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support (fun t => wpOrbitalHeatLimit M θ t/t)
      from fun t ht => (hp t ht).ne')]
  rw [Real.volume_Ioi]
  simp

end WP.V5.Stage1.RegularizedHeat
