import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergLocalAnalytic
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantWholeIntegral

/-! The original Selberg derivative and its WP mean limit in Corollary 19.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- The canonical germ on the exact physical WP surface. -/
def actualWpSelbergLocalAnalytic {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (z : ℂ) : ℂ :=
  if hs : WP.Stable g n then actualOrientedSelbergLocalAnalytic (sourceLift W g n hs X).group z else 0

include E hE in
/-- The original actual WP Selberg germ agrees locally with the literal
positive oriented Euler product and has the simple zero and derivative
specified by Appendix V.5. -/
theorem actual_wp_selberg_local_germ {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) :
    AnalyticAt ℂ (actualWpSelbergLocalAnalytic W X) 1 ∧
      actualWpSelbergLocalAnalytic W X 1 = 0 ∧
      HasDerivAt (actualWpSelbergLocalAnalytic W X)
        (Complex.ofReal (Real.exp (Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral W X))) 1 ∧
      ∀ᶠ s : ℝ in 𝓝[Ioi (1:ℝ)] 1,
        actualWpSelbergLocalAnalytic W X (s:ℂ) =
          (actualOrientedSelbergEulerReal (sourceLift W g n hs X).group s:ℂ) := by
  let L := sourceLift W g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) L
  have hSame (t : ℝ) : actualOrientedOrbitalHeatReal L.group t =
      (actualWpFullHeatOrbital W X (t:ℂ)).re := by
    simp only [actualOrientedOrbitalHeatReal,actualWpFullHeatOrbital,dite_eq_left hs,L]
  have hSmall : IntegrableOn (fun t : ℝ => actualOrientedOrbitalHeatReal L.group t/t) (Ioo 0 1) := by
    simpa only [hSame] using actual_wp_orbital_heat_fixed_small_integrable W hs X
  have hLarge : ∃ δ : ℝ, 0 < δ ∧
      IntegrableOn (fun t : ℝ => Real.exp (δ*t)*|(actualOrientedOrbitalHeatReal L.group t-1)/t|) (Ioi 1) := by
    simpa only [hSame] using actual_wp_orbital_heat_fixed_large_moment W hGraph E hE hs X
  have hZ : actualWpSelbergLocalAnalytic W X = actualOrientedSelbergLocalAnalytic L.group := by
    funext z
    simp only [actualWpSelbergLocalAnalytic,dite_eq_left hs,L]
  rw [hZ]
  simpa only [orientedOrbitalHeatIntegral,actualWpOrbitalHeatIntegral,hSame,L] using
    actual_oriented_selberg_local_germ L.group hf hSmall hLarge

include E hE in
/-- Exact sign and logarithmic normalization of the original Selberg
derivative on each actual stable WP surface. -/
theorem actual_wp_selberg_derivative_log {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) :
    0 < (deriv (actualWpSelbergLocalAnalytic W X) 1).re ∧
      Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re =
        Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral W X := by
  have h := (actual_wp_selberg_local_germ W hGraph E hE hs X).2.2.1.deriv
  rw [h,Complex.ofReal_re,Real.log_exp]
  exact ⟨Real.exp_pos _,rfl⟩

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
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
/-- The Selberg part of (19.17), for the actual positive derivative of
the original oriented Euler product at one. -/
theorem actual_wp_selberg_log_derivative_L1
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0≤θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
      Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      |Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re/(ns i:ℝ)+wpOrbitalHeatLimitIntegral M θ|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨hInt,hL⟩ := actual_wp_whole_orbital_integral_L1 Top A AC B W hGraph E hE S RH MI Slices M N
    gs ns hn θ hθ hRate
  let γ := Real.eulerMascheroniConstant
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let I := wpOrbitalHeatLimitIntegral M θ
  let j (i : ℕ) (X : Ω i) := actualWpOrbitalHeatIntegral W X/(ns i:ℝ)
  let s (i : ℕ) (X : Ω i) := Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re/(ns i:ℝ)
  have hS : ∀ᶠ i in atTop, Integrable (s i) (μ i) ∧
      (∫ X, |s i X+I| ∂μ i) ≤ |γ|/(ns i:ℝ)+(∫ X, |j i X-I| ∂μ i) := by
    filter_upwards [hn.eventually_ge_atTop 3,hInt] with i hni hi
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G _ _ hs (by omega)
    have hnR : 0≤(ns i:ℝ) := Nat.cast_nonneg _
    have he (X : Ω i) : s i X = γ/(ns i:ℝ)-j i X := by
      dsimp [s,j,γ]
      rw [(actual_wp_selberg_derivative_log W hGraph E hE hs X).2,sub_div]
    have hJ : Integrable (j i) (μ i) := hi
    have hsI : Integrable (s i) (μ i) :=
      ((integrable_const (γ/(ns i:ℝ))).sub hJ).congr (ae_of_all _ (fun X => (he X).symm))
    have hAbs : Integrable (fun X => |s i X+I|) (μ i) := (hsI.add (integrable_const I)).abs
    have hJabs : Integrable (fun X => |j i X-I|) (μ i) := (hJ.sub (integrable_const I)).abs
    have hBound (X : Ω i) : |s i X+I| ≤ |γ|/(ns i:ℝ)+|j i X-I| := by
      rw [he,show γ/(ns i:ℝ)-j i X+I = γ/(ns i:ℝ)-(j i X-I) by ring]
      simpa only [abs_div,abs_of_nonneg hnR] using abs_sub (γ/(ns i:ℝ)) (j i X-I)
    refine ⟨hsI,(integral_mono hAbs ((integrable_const (|γ|/(ns i:ℝ))).add hJabs) hBound).trans_eq ?_⟩
    have hEq : (∫ X : Ω i, |γ|/(ns i:ℝ)+|j i X-I| ∂μ i) =
        (∫ _ : Ω i, |γ|/(ns i:ℝ) ∂μ i)+(∫ X, |j i X-I| ∂μ i) := by
      simpa only [Pi.add_apply] using (integral_add (integrable_const (|γ|/(ns i:ℝ))) hJabs)
    simp only [Pi.add_apply]
    rw [hEq,integral_const]
    simp
  have hΓ : Tendsto (fun i => |γ|/(ns i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop _
  have hL' : Tendsto (fun i => |γ|/(ns i:ℝ)+(∫ X, |j i X-I| ∂μ i)) atTop (𝓝 0) := by
    simpa only [zero_add] using hΓ.add hL
  exact ⟨hS.mono (fun _ h => h.1),
    squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
      (hS.mono (fun _ h => h.2)) hL'⟩

end WP.V5.Stage1.RegularizedHeat
