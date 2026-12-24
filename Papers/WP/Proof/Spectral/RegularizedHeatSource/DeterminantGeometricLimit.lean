import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometric
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantComplexSelbergSource

/-! The original area-normalized WP determinant limit in Corollary 19.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource WP.Task2.CoefficientsWindows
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

private theorem surface_area_per_cusp_tendsto (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop) (θ : ℝ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)) :
    Tendsto (fun i => surfaceArea (gs i) (ns i)/(ns i:ℝ)) atTop (𝓝 (2*Real.pi*(1+2*θ))) := by
  have hN : Tendsto (fun i => (ns i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hN₀ : Tendsto (fun i => (2:ℝ)/(ns i:ℝ)) atTop (𝓝 0) := hN.const_div_atTop _
  have h := (((hRate.const_mul 2).sub hN₀).add_const 1).const_mul (2*Real.pi)
  rw [sub_zero,add_comm (2*θ) 1] at h
  apply h.congr'
  filter_upwards [hn.eventually_ge_atTop 3] with i hni
  have hn₀ : (ns i:ℝ) ≠ 0 := by exact_mod_cast (by omega : ns i ≠ 0)
  dsimp only [surfaceArea]
  rw [mul_div_assoc,add_div,sub_div,mul_div_assoc,div_self hn₀]

include E hE S RH MI N in
/-- The second limit of (19.17) on the original WP law and for the
determinant defined by the literal geometric Mellin integral (19.16). -/
theorem actual_wp_geometric_log_determinant_L1
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0≤θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
      actualWpGeometricLogDeterminant W X / surfaceArea (gs i) (ns i)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      |actualWpGeometricLogDeterminant W X / surfaceArea (gs i) (ns i) -
        (hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral M θ/(2*Real.pi*(1+2*θ)))|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨hS,hL⟩ := actual_wp_selberg_log_derivative_L1 Top A AC B W hGraph E hE S RH MI Slices M N
    gs ns hn θ hθ hRate
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let I := wpOrbitalHeatLimitIntegral M θ
  let EH := hyperbolicPlaneDeterminantDensity
  let aθ := 2*Real.pi*(1+2*θ)
  let ar (i : ℕ) := surfaceArea (gs i) (ns i)
  let v (i : ℕ) := (ns i:ℝ)/ar i
  let Z (i : ℕ) (X : Ω i) := Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re/(ns i:ℝ)
  let F (i : ℕ) (X : Ω i) := actualWpGeometricLogDeterminant W X/ar i
  let b := EH-I/aθ
  have ha : 0<aθ := by dsimp only [aθ]; positivity
  have hv : Tendsto v atTop (𝓝 aθ⁻¹) := by
    simpa only [v,ar,inv_div] using (surface_area_per_cusp_tendsto gs ns hn θ hRate).inv₀ ha.ne'
  have hVabs : Tendsto (fun i => |v i|) atTop (𝓝 |aθ⁻¹|) := hv.abs
  let err (i : ℕ) := |I*(aθ⁻¹-v i)|
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=aθ⁻¹)).sub hv).const_mul I
    simpa only [err,sub_self,mul_zero,abs_zero] using h.abs
  have hL' : Tendsto (fun i => |v i| *(∫ X, |Z i X+I| ∂μ i)+err i) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hVabs.mul hL).add hErr
  have hEst : ∀ᶠ i in atTop, Integrable (F i) (μ i) ∧
      (∫ X, |F i X-b| ∂μ i) ≤ |v i| *(∫ X, |Z i X+I| ∂μ i)+err i := by
    filter_upwards [hn.eventually_ge_atTop 3,hS] with i hni hi
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ hs (by omega)
    have hnR : 3 ≤ (ns i:ℝ) := by exact_mod_cast hni
    have hn₀ : (ns i:ℝ) ≠ 0 := by linarith
    have har : 0<ar i := by
      unfold ar surfaceArea
      exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (gs i)])
    have hEq (X : Ω i) : F i X = EH+v i*Z i X := by
      dsimp only [F,Z,v,ar,EH]
      rw [actual_wp_geometric_log_determinant_eq W hGraph E hE hs X]
      have har₀ : surfaceArea (gs i) (ns i) ≠ 0 := har.ne'
      field_simp
    have hZ : Integrable (Z i) (μ i) := hi
    have hF : Integrable (F i) (μ i) :=
      ((integrable_const EH).add (hZ.const_mul (v i))).congr
        (ae_of_all _ (fun X => (hEq X).symm))
    have hBound (X : Ω i) : |F i X-b| ≤ |v i| *|Z i X+I|+err i := by
      rw [hEq,show EH+v i*Z i X-b = v i*(Z i X+I)+I*(aθ⁻¹-v i) by dsimp [b]; rw [div_eq_mul_inv]; ring]
      simpa only [abs_mul,err] using (abs_add_le (v i*(Z i X+I)) (I*(aθ⁻¹-v i)))
    have hZI : Integrable (fun X : Ω i => |v i| * |Z i X+I|) (μ i) :=
      (hZ.add (integrable_const I)).abs.const_mul |v i|
    have hB : Integrable (fun X : Ω i => |v i| * |Z i X+I|+err i) (μ i) :=
      hZI.add (integrable_const (err i))
    refine ⟨hF,(integral_mono (hF.sub (integrable_const b)).abs hB hBound).trans_eq ?_⟩
    rw [integral_add hZI (integrable_const (err i)),integral_const_mul,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact ⟨hEst.mono (fun _ h => h.1),
    squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
      (hEst.mono (fun _ h => h.2)) hL'⟩

include E hE S RH MI N in
/-- Corollary 19.5 on the same original WP laws, including the strict
comparison with the plane density at every nonnegative cusp ratio. -/
theorem actual_wp_cusp_density_determinant
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0≤θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)) :
    (∀ q : ℝ, 0≤q → IntegrableOn (fun t => wpOrbitalHeatLimit M q t/t) (Ioi 0) ∧
      0<wpOrbitalHeatLimitIntegral M q) ∧
    ContinuousOn (wpOrbitalHeatLimitIntegral M) (Ici 0) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      |Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re/(ns i:ℝ)+wpOrbitalHeatLimitIntegral M θ|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      |actualWpGeometricLogDeterminant W X / surfaceArea (gs i) (ns i) -
        (hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral M θ/(2*Real.pi*(1+2*θ)))|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) ∧
    hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral M θ/(2*Real.pi*(1+2*θ)) <
      hyperbolicPlaneDeterminantDensity := by
  obtain ⟨hPos,hCont⟩ := wp_orbital_heat_limit_integral_properties Top A AC B W hGraph E hE S RH MI Slices M N
  have hSelberg := (actual_wp_selberg_log_derivative_L1 Top A AC B W hGraph E hE S RH MI Slices M N
    gs ns hn θ hθ hRate).2
  have hGeom := (actual_wp_geometric_log_determinant_L1 Top A AC B W hGraph E hE S RH MI Slices M N
    gs ns hn θ hθ hRate).2
  refine ⟨hPos,hCont,hSelberg,hGeom,sub_lt_self _ (div_pos (hPos θ hθ).2 ?_)⟩
  positivity

end WP.V5.Stage1.RegularizedHeat
