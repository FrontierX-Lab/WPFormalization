import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTimeMean
import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! The integrated upper tail of the actual WP heat with its zero mode removed. -/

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
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H Top) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

private theorem orbital_wp_continuous_positive_time {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    ContinuousOn (fun t : ℝ => actualWpFullHeatOrbital W X (t:ℂ)) (Ioi 0) := by
  let L := sourceLift W g n hs X
  have hh := actual_full_orbital_heat_analyticOnNhd L.group
    (source_lift_finite_area (A.model g n X).surface (AC.complete_domain g n X) L)
  have hMap : MapsTo ((↑) : ℝ → ℂ) (Ioi 0) {z : ℂ | 0 < z.re} := by
    intro t ht
    change 0 < t at ht
    simpa only [mem_ofPred_eq, Complex.ofReal_re] using ht
  simpa only [actualWpFullHeatOrbital,dite_eq_left hs, Function.comp_def] using
    hh.continuousOn.comp Complex.continuous_ofReal.continuousOn hMap

include hGraph E hE S RH MI Slices M N in
/-- Both large-time bounds in (V.15), with the time integral and WP
expectation applied to the same actual orbital heat. -/
theorem actual_wp_orbital_heat_large_time_with_time_integrability
    (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      (∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability G g n) ≤ C/Real.sqrt t) ∧
      (∀ T : ℝ, 2 ≤ T →
        (∀ᵐ X : G.Moduli g n (fun _ => 0) ∂wpProbability G g n,
          IntegrableOn (fun t : ℝ => ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t)) (Ioi T)) ∧
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          ∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t))
          (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          (∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t))
          ∂wpProbability G g n) ≤ C/Real.sqrt T) := by
  obtain ⟨C,hC,n₀,hn₃,hMean⟩ :=
    actual_wp_orbital_heat_sub_one_mean Top A AC B W hGraph E hE S RH MI Slices M N α hα
  refine ⟨2*C,by positivity,n₀,hn₃,fun g n hn hgn => ⟨?_,?_⟩⟩
  · intro t ht
    have h := hMean g n hn hgn t ht
    exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  let Ω := G.Moduli g n (fun _ => 0)
  let π := wpProbability G g n
  let : IsProbabilityMeasure π := positive_cusps_probability G g n hs (by omega)
  let μ := (volume : Measure ℝ).restrict (Ioi T)
  let heat (t : ℝ) (X : Ω) := ‖actualWpFullHeatOrbital W X ((max 2 t:ℝ):ℂ)-1‖/((n:ℝ)*max 2 t)
  let major (t : ℝ) := C * t^(-(3/2:ℝ))
  have hm (x : ℝ) : 0 < max (2:ℝ) x := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have hf (t : ℝ) (X : Ω) : 0 ≤ heat t X := by
    exact div_nonneg (norm_nonneg _) (mul_nonneg hnR.le (hm t).le)
  have hM : Measurable (Function.uncurry heat) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro X
      have hCont (x : ℝ) :
          ContinuousAt (fun t : ℝ => actualWpFullHeatOrbital W X (((max 2 t:ℝ):ℝ):ℂ)) x := by
        have h := orbital_wp_continuous_positive_time Top A AC B W hs X (max 2 x) (hm x)
        have h' := h.continuousAt (Ioi_mem_nhds (hm x))
        exact h'.comp ((continuous_const.max continuous_id).continuousAt)
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ((hCont x).sub continuousAt_const).norm.div
        ((continuous_const.mul (continuous_const.max continuous_id)).continuousAt)
        (ne_of_gt (mul_pos hnR (hm x)))
    · intro t
      have ht : 0 < (((max 2 t:ℝ)):ℂ).re := by simpa only [Complex.ofReal_re] using hm t
      exact ((actual_wp_full_heat_orbital_measurable W Top AC _ ht).sub measurable_const).norm.div_const _
  have hMajor : Integrable major μ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hT0).const_mul C
  have hAep : ∀ᵐ t : ℝ ∂μ, t ∈ Ioi T := ae_restrict_mem measurableSet_Ioi
  have hSlice (t : ℝ) (ht : t ∈ Ioi T) :
      Integrable (heat t) π ∧ (∫ X, heat t X ∂π) ≤ major t := by
    have ht₂ : 2 ≤ t := hT.trans ht.le
    have ht₀ : 0 < t := hT0.trans ht
    have hh := hMean g n hn hgn t ht₂
    have hEq : heat t = fun X => (‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ))/t := by
      ext X
      simp only [heat,max_eq_right ht₂,div_div]
    rw [hEq]
    refine ⟨hh.1.div_const _,?_⟩
    rw [integral_div]
    have hpow : t^((3:ℝ)/2) = Real.sqrt t*t := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add ht₀,Real.rpow_one,←Real.sqrt_eq_rpow]
    calc
      _ ≤ (C/Real.sqrt t)/t := div_le_div_of_nonneg_right hh.2 ht₀.le
      _ = _ := by
        change (C/Real.sqrt t)/t = C * t^(-(3/2:ℝ))
        rw [Real.rpow_neg ht₀.le,hpow,div_div,div_eq_mul_inv]
  have hProd : Integrable (Function.uncurry heat) (μ.prod π) := by
    refine ⟨hM.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ hM.enorm.aemeasurable]
    have hh :
        (∫⁻ t, ∫⁻ X, ‖heat t X‖ₑ ∂π ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (major t) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hAep] with t ht
      simp_rw [Real.enorm_eq_ofReal (hf t _)]
      rw [←ofReal_integral_eq_lintegral_ofReal (hSlice t ht).1
        (ae_of_all _ (hf t))]
      exact ENNReal.ofReal_le_ofReal (hSlice t ht).2
    have hMajorFin : (∫⁻ t, ENNReal.ofReal (major t) ∂μ) < ⊤ := by
      apply lt_of_le_of_lt
      · exact lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (le_abs_self (major t)))
      · simpa only [Real.enorm_eq_ofReal_abs] using (hasFiniteIntegral_iff_enorm.mp hMajor.hasFiniteIntegral)
    exact hh.trans_lt hMajorFin
  have hExpected :
      (∫ X, (∫ t, heat t X ∂μ) ∂π) ≤ 2*C/Real.sqrt T := by
    calc
      _ = ∫ t, (∫ X, heat t X ∂π) ∂μ := (integral_integral_swap hProd).symm
      _ ≤ _ := ?_
    have hLeft : Integrable (fun t => ∫ X, heat t X ∂π) μ := hProd.integral_prod_left
    have hh := integral_mono_ae hLeft hMajor (hAep.mono (fun t ht => (hSlice t ht).2))
    refine hh.trans_eq ?_
    change (∫ t in Ioi T, C * t^(-(3/2:ℝ))) = _
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hT0]
    have hexp : (-(3/2:ℝ))+1 = -(1/2:ℝ) := by norm_num
    rw [hexp,Real.rpow_neg hT0.le,←Real.sqrt_eq_rpow]
    ring
  have hTail (X : Ω) :
      (∫ t, heat t X ∂μ) =
        ∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t) := by
    apply integral_congr_ae
    filter_upwards [hAep] with t ht
    simp only [heat,max_eq_right (hT.trans ht.le)]
  have hInner : ∀ᵐ X : Ω ∂π, Integrable (fun t : ℝ => heat t X) μ := hProd.prod_left_ae
  refine ⟨?_,hProd.integral_prod_right.congr (ae_of_all _ hTail),by simpa only [hTail] using hExpected⟩
  filter_upwards [hInner] with X hX
  apply hX.congr
  filter_upwards [hAep] with t ht
  simp only [heat,max_eq_right (hT.trans ht.le)]

include hGraph E hE S RH MI Slices M N in
/-- Both original endpoint inequalities. -/
theorem actual_wp_orbital_heat_large_time
    (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      (∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability G g n) ≤ C/Real.sqrt t) ∧
      (∀ T : ℝ, 2 ≤ T →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          ∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t))
          (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          (∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t))
          ∂wpProbability G g n) ≤ C/Real.sqrt T) := by
  obtain ⟨C,hC,n₀,hn₃,h⟩ :=
    actual_wp_orbital_heat_large_time_with_time_integrability Top A AC B W hGraph E hE S RH MI Slices M N α hα
  refine ⟨C,hC,n₀,hn₃,fun g n hn hd => ⟨(h g n hn hd).1,?_⟩⟩
  intro T hT
  exact ((h g n hn hd).2 T hT).2

end WP.V5.Stage1.RegularizedHeat
