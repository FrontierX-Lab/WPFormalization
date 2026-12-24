import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantHeatEndpoints
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalPositivity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Finiteness and density continuity of the limiting integral in (19.15). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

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
private theorem wp_orbital_heat_integral_majorant (a₀ : ℝ) (ha₀ : 0 ≤ a₀) :
    ∃ major : ℝ → ℝ, IntegrableOn major (Ioi 0) ∧
      ∀ θ ∈ Icc (0:ℝ) a₀, ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0),
        ‖wpOrbitalHeatLimit M θ t / t‖ ≤ major t := by
  obtain ⟨C,hC,h⟩ := wp_orbital_heat_limit_uniform_endpoints
    Top A AC B W hGraph E hE S RH MI Slices M N a₀ ha₀
  let lo (t : ℝ) := C*t^(-(1/2:ℝ))
  let hi (t : ℝ) := C*t^(-(3/2:ℝ))
  let major := (Ioc (0:ℝ) 1).indicator lo + (Ioi (1:ℝ)).indicator hi
  have hLo : Integrable ((Ioc (0:ℝ) 1).indicator lo) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (by norm_num : -1 < -(1/2:ℝ))).1.const_mul C
  have hHi : Integrable ((Ioi (1:ℝ)).indicator hi) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one).const_mul C
  refine ⟨major,(hLo.add hHi).mono_measure Measure.restrict_le_self,fun θ hθ => ?_⟩
  obtain ⟨hn,hl,hh⟩ := h θ hθ
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioi (a:=0))] with t ht
  have ht' : 0 < t := ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hn t ht') ht'.le)]
  by_cases hT : t ≤ 1
  · have hm : major t = C*t^(-(1/2:ℝ)) := by
      simp only [major,Pi.add_apply,Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,hT⟩),
        Set.indicator_of_notMem (show t ∉ Ioi (1:ℝ) from not_lt.mpr hT),add_zero,lo]
    rw [hm,Real.rpow_neg ht'.le,←Real.sqrt_eq_rpow]
    calc
      _ ≤ (C*Real.sqrt t)/t := div_le_div_of_nonneg_right (hl t ht' hT) ht'.le
      _ = C*(Real.sqrt t)⁻¹ := by
        rw [←div_eq_mul_inv]
        apply (div_eq_div_iff ht'.ne' hs.ne').mpr
        rw [mul_assoc,Real.mul_self_sqrt ht'.le]
  · have hT' := lt_of_not_ge hT
    have hm : major t = C*t^(-(3/2:ℝ)) := by
      simp only [major,Pi.add_apply,Set.indicator_of_notMem (fun ht₀ : t ∈ Ioc (0:ℝ) 1 => hT ht₀.2),
        Set.indicator_of_mem (show t ∈ Ioi (1:ℝ) from hT'),zero_add,hi]
    have hpow : t^((3:ℝ)/2) = Real.sqrt t*t := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add ht',Real.rpow_one,←Real.sqrt_eq_rpow]
    calc
      _ ≤ (C/Real.sqrt t)/t := div_le_div_of_nonneg_right (hh t hT'.le) ht'.le
      _ = _ := by rw [hm,Real.rpow_neg ht'.le,hpow,div_div,div_eq_mul_inv]

include E hE S RH MI N in
/-- The finite original orbital integral is continuous at all densities,
including the cusp-dominated endpoint. -/
theorem wp_orbital_heat_limit_integral_finite_continuous :
    (∀ θ : ℝ, 0 ≤ θ →
      IntegrableOn (fun t => wpOrbitalHeatLimit M θ t / t) (Ioi 0)) ∧
    ContinuousOn (wpOrbitalHeatLimitIntegral M) (Ici 0) := by
  have hMeas (θ : ℝ) (hθ : 0 ≤ θ) :
      AEStronglyMeasurable (fun t => wpOrbitalHeatLimit M θ t/t)
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((wp_orbital_heat_limit_time_continuousOn W Top MI AC Slices M N hGraph E hE θ hθ).div
      continuousOn_id (fun _ h => ne_of_gt h)).aestronglyMeasurable measurableSet_Ioi
  constructor
  · intro θ hθ
    obtain ⟨m,hm,hDom⟩ := wp_orbital_heat_integral_majorant
      Top A AC B W hGraph E hE S RH MI Slices M N θ hθ
    exact hm.mono' (hMeas θ hθ) (hDom θ ⟨hθ,le_rfl⟩)
  · intro θ hθ
    have hθ' : 0 ≤ θ := hθ
    let a := θ+1
    have ha : 0 ≤ a := by dsimp [a]; linarith
    obtain ⟨m,hm,hDom⟩ := wp_orbital_heat_integral_majorant
      Top A AC B W hGraph E hE S RH MI Slices M N a ha
    have hIn : ∀ᶠ ϑ : ℝ in 𝓝[Ici 0] θ, ϑ ∈ Icc 0 a := by
      have hLt : θ < a := by dsimp [a]; linarith
      have hA : ∀ᶠ ϑ : ℝ in 𝓝[Ici 0] θ, ϑ < a :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hLt)
      filter_upwards [self_mem_nhdsWithin,hA] with ϑ h₀ h₁
      exact ⟨h₀,h₁.le⟩
    unfold wpOrbitalHeatLimitIntegral
    apply continuousWithinAt_of_dominated (bound := m)
    · exact hIn.mono (fun ϑ hϑ => hMeas ϑ hϑ.1)
    · exact hIn.mono hDom
    · exact hm
    · filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioi (a:=0))]
      with t ht
      have ht' : 0 < t := ht
      exact ((wp_orbital_heat_limit_density_continuousOn W Top MI AC Slices M N t ht') θ hθ).div_const t

include E hE S RH MI N in
/-- The literal limiting integral of (19.15) is finite, strictly
positive and continuous at every finite nonnegative density. -/
theorem wp_orbital_heat_limit_integral_properties :
    (∀ θ : ℝ, 0 ≤ θ →
      IntegrableOn (fun t => wpOrbitalHeatLimit M θ t / t) (Ioi 0) ∧
      0 < wpOrbitalHeatLimitIntegral M θ) ∧
    ContinuousOn (wpOrbitalHeatLimitIntegral M) (Ici 0) := by
  obtain ⟨hI,hCont⟩ := wp_orbital_heat_limit_integral_finite_continuous
    Top A AC B W hGraph E hE S RH MI Slices M N
  exact ⟨fun θ hθ => ⟨hI θ hθ, wp_orbital_heat_limit_integral_strictly_positive
    Top A AC B W MI Slices M N θ hθ (hI θ hθ)⟩,hCont⟩

end WP.V5.Stage1.RegularizedHeat
