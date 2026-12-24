import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The original time-integrated lower endpoint in (V.14), using the same
actual heat series and the original, finite WP probability law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.CuspUniform
open WP.V5.Stage1.RegularizedGeometric SimpleHeat WP.Probability
open WP.V5.Task2.CriticalMoving.Wrappers WP.Task2.CoefficientsWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open WP.V5.Spectral.InverseShort
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B)
  (MI : MirzakhaniIntegration G H Top) (S : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource S M)

include Top AC B W MI S M N in
/-- Both small-time estimates of (V.14). The expected time integral
starts at zero, with no artificial fixed lower time bound. -/
theorem actual_wp_orbital_heat_small_time_with_time_integrability (a₀ : ℝ) (ha₀ : 0<a₀) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 3≤N₀ ∧
      ∀ g n : ℕ, N₀≤n → a₀*(g:ℝ)≤(n:ℝ) →
        (∀ t : ℝ, 0<t → t≤1 →
          Integrable (fun X : G.Moduli g n (fun _=>0) =>
            (actualWpFullHeatOrbital W X (t:ℂ)).re/(n:ℝ)) (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _=>0), (actualWpFullHeatOrbital W X (t:ℂ)).re/(n:ℝ)
            ∂wpProbability G g n) ≤ C*Real.sqrt t) ∧
        (∀ ε : ℝ, 0<ε → ε≤1 →
        (∀ᵐ X : G.Moduli g n (fun _ => 0) ∂wpProbability G g n,
          IntegrableOn (fun t : ℝ => (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t)) (Ioc (0:ℝ) ε)) ∧
          Integrable (fun X : G.Moduli g n (fun _=>0) =>
            ∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t))
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _=>0),
            (∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t))
            ∂wpProbability G g n) ≤ C*Real.sqrt ε) := by
  obtain ⟨C,hC,N₀,hN,hMean⟩ := actual_wp_small_time_orbital_mean Top MI AC B W S M N a₀ ha₀
  refine ⟨2*C,by positivity,N₀,hN,fun g n hn hD => ⟨?_,?_⟩⟩
  · intro t ht ht1
    obtain ⟨hi,hb⟩ := hMean g n hn hD t ht ht1
    exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg t))⟩
  intro ε hε hε1
  have hn3 := hN.trans hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  let Ω := G.Moduli g n (fun _=>0)
  let π := wpProbability G g n
  let _ : IsProbabilityMeasure π := positive_cusps_probability G g n hs (by omega)
  let I := Ioi (0:ℝ)
  let e : I → ℝ := Subtype.val
  let η := (volume : Measure ℝ).restrict (Ioc 0 ε)
  let μ := Measure.comap e η
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have heMap : Measure.map e μ = η := by
    rw [he.map_comap,show range e=Ioi (0:ℝ) from Subtype.range_coe_subtype,Measure.restrict_restrict measurableSet_Ioi]
    rw [inter_eq_right.mpr (fun _ h => h.1)]
  let _ : IsFiniteMeasure η := ⟨by simp [η,Real.volume_Ioc]⟩
  let _ : IsFiniteMeasure μ := ⟨by
    rw [he.comap_apply]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top η univ)⟩
  let heat (t : I) (X : Ω) : ℝ := (actualWpFullHeatOrbital W X (t.val:ℂ)).re/((n:ℝ)*t.val)
  let major (t : ℝ) := C*t^(-(1/2:ℝ))
  have hf (t : I) (X : Ω) : 0≤heat t X :=
    div_nonneg (actual_wp_full_heat_orbital_real_nonnegative W X t.val t.property).2
      (mul_nonneg hnR.le t.property.le)
  have hM : Measurable (Function.uncurry heat) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro X
      let L := sourceLift W g n hs X
      have hh := actual_full_orbital_heat_analyticOnNhd L.group (source_actual_area_finite W hs X)
      have hMap : MapsTo ((↑) : ℝ → ℂ) I {z : ℂ | 0 < z.re} := by
        intro t ht
        change 0 < t at ht
        simpa only [mem_ofPred_eq,Complex.ofReal_re] using ht
      have hCont : ContinuousOn (fun t : ℝ => actualWpFullHeatOrbital W X (t:ℂ)) I := by
        simpa only [actualWpFullHeatOrbital,dite_eq_left hs,Function.comp_def] using
          hh.continuousOn.comp Complex.continuous_ofReal.continuousOn hMap
      have hVal := Complex.continuous_re.comp hCont.domRestrict
      exact hVal.div (continuous_const.mul continuous_subtype_val)
        (fun t => (mul_pos hnR t.property).ne')
    · intro t
      have ht : 0<(t.val:ℂ).re := by rw [Complex.ofReal_re]; exact t.property
      exact (Complex.continuous_re.measurable.comp
        (actual_wp_full_heat_orbital_measurable W Top AC _ ht)).div_const _
  have hMajorTime : Integrable major η :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=ε) (by norm_num : -1 < -(1/2:ℝ))).1.const_mul C
  have hMajor : Integrable (fun t : I => major t.val) μ := by
    change Integrable (major ∘ e) μ
    rw [←he.integrable_map_iff,heMap]
    exact hMajorTime
  have hAe : ∀ᵐ t : I ∂μ, t.val∈Ioc (0:ℝ) ε := by
    apply he.ae_map_iff.mp
    rw [heMap]
    exact ae_restrict_mem measurableSet_Ioc
  have hSlice (t : I) (ht : t.val∈Ioc (0:ℝ) ε) :
      Integrable (heat t) π ∧ (∫ X, heat t X ∂π) ≤ major t.val := by
    have ht₀ : 0<t.val := ht.1
    have h := hMean g n hn hD t.val ht₀ (ht.2.trans hε1)
    have hEq : heat t = fun X => ((actualWpFullHeatOrbital W X (t.val:ℂ)).re/(n:ℝ))/t.val := by
      ext X
      simp only [heat,div_div]
    rw [hEq]
    refine ⟨h.1.div_const _,?_⟩
    rw [integral_div]
    refine (div_le_div_of_nonneg_right h.2 ht₀.le).trans_eq ?_
    change (C*Real.sqrt t.val)/t.val = C*t.val^(-(1/2:ℝ))
    rw [Real.rpow_neg ht₀.le,←Real.sqrt_eq_rpow]
    field_simp
    nlinarith [Real.sq_sqrt ht₀.le]
  have hProd : Integrable (Function.uncurry heat) (μ.prod π) := by
    refine ⟨hM.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ hM.enorm.aemeasurable]
    have hh :
        (∫⁻ t, ∫⁻ X, ‖heat t X‖ₑ ∂π ∂μ) ≤ ∫⁻ t : I, ENNReal.ofReal (major t.val) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hAe] with t ht
      simp_rw [Real.enorm_eq_ofReal (hf t _)]
      rw [←ofReal_integral_eq_lintegral_ofReal (hSlice t ht).1 (ae_of_all _ (hf t))]
      exact ENNReal.ofReal_le_ofReal (hSlice t ht).2
    have hMajorFin : (∫⁻ t : I, ENNReal.ofReal (major t.val) ∂μ) < ⊤ := by
      apply lt_of_le_of_lt
      · exact lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (le_abs_self (major t.val)))
      · simpa only [Real.enorm_eq_ofReal_abs] using (hasFiniteIntegral_iff_enorm.mp hMajor.hasFiniteIntegral)
    exact hh.trans_lt hMajorFin
  have hExpected : (∫ X, (∫ t : I, heat t X ∂μ) ∂π) ≤ (2*C)*Real.sqrt ε := by
    calc
      _ = ∫ t : I, (∫ X, heat t X ∂π) ∂μ := (integral_integral_swap hProd).symm
      _ ≤ ∫ t : I, major t.val ∂μ :=
        integral_mono_ae hProd.integral_prod_left hMajor (hAe.mono (fun t ht => (hSlice t ht).2))
      _ = ∫ t in Ioc (0:ℝ) ε, major t := by rw [←he.integral_map,heMap]
      _ = _ := by
        change (∫ t in Ioc (0:ℝ) ε, C*t^(-(1/2:ℝ))) = _
        rw [←intervalIntegral.integral_of_le hε.le,intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ))),
          show (-(1/2:ℝ))+1=1/2 by norm_num]
        simp only [←Real.sqrt_eq_rpow,Real.sqrt_zero,sub_zero]
        ring
  have hTail (X : Ω) : (∫ t : I, heat t X ∂μ) =
      ∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t) := by
    have h := he.integral_map (μ:=μ) (fun t : ℝ =>
      (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t))
    rw [heMap] at h
    exact h.symm
  have hInner : ∀ᵐ X : Ω ∂π, Integrable (fun t : I => heat t X) μ := hProd.prod_left_ae
  refine ⟨?_,hProd.integral_prod_right.congr (ae_of_all _ hTail),by simpa only [hTail] using hExpected⟩
  filter_upwards [hInner] with X hX
  change Integrable (fun t : ℝ => (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t)) η
  rw [←heMap,he.integrable_map_iff]
  exact hX

include Top AC B W MI S M N in
/-- Both original endpoint inequalities. -/
theorem actual_wp_orbital_heat_small_time (a₀ : ℝ) (ha₀ : 0<a₀) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 3≤N₀ ∧
      ∀ g n : ℕ, N₀≤n → a₀*(g:ℝ)≤(n:ℝ) →
        (∀ t : ℝ, 0<t → t≤1 →
          Integrable (fun X : G.Moduli g n (fun _=>0) =>
            (actualWpFullHeatOrbital W X (t:ℂ)).re/(n:ℝ)) (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _=>0), (actualWpFullHeatOrbital W X (t:ℂ)).re/(n:ℝ)
            ∂wpProbability G g n) ≤ C*Real.sqrt t) ∧
        (∀ ε : ℝ, 0<ε → ε≤1 →
          Integrable (fun X : G.Moduli g n (fun _=>0) =>
            ∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t))
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _=>0),
            (∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t))
            ∂wpProbability G g n) ≤ C*Real.sqrt ε) := by
  obtain ⟨C,hC,N₀,hN,h⟩ := actual_wp_orbital_heat_small_time_with_time_integrability Top A AC B W MI S M N a₀ ha₀
  refine ⟨C,hC,N₀,hN,fun g n hn hd => ⟨(h g n hn hd).1,?_⟩⟩
  intro ε hε hε₁
  exact ((h g n hn hd).2 ε hε hε₁).2

end WP.V5.Stage1.RegularizedHeat
