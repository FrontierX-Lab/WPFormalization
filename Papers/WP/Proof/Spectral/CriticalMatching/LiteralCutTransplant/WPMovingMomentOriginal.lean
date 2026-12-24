import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMomentDiscard
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFractionalSource

/-! The actual gap moments on the original moving WP source. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External WP.RandomGeometry WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.Local.CoreSL
open WP.V5.Critical.DisjointPants WP.V5.Stage1.FixedEnergy WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open Filter Set MeasureTheory ProbabilityTheory Real Asymptotics
open scoped _root_.Topology NNReal

universe u v w z

set_option maxHeartbeats 0 in
-- The moment comparison uses the exact source catalogue and its original cutoff.
/-- The original logarithmic and superlinear actual gap moments, variance
and relative-mean concentration on the actual WP source with the original
cutoff catalogue and a proved uniform relative expected discard. -/
theorem wp_moving_large_gap_moments_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    (∃ E₀ : ℝ, 0<E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g-edgeIntensityConstant*(c g)^2*log (1/(c g)^2)|≤E₀*(c g)^2) ∧
    (∀ p : ℝ, 1<p → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p)))) ∧
    (0<K₂ ∧ Tendsto (fun g => variance (E g) (wpProbability G g (n g))/(K₂*(c g)^2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
        (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0)) := by
  obtain ⟨C,hC,hDiscard⟩ := original_moment_catalogue_relative_discard AC Cuts RG MI W n hc hclog
  have hRate : ∀ᶠ g : ℕ in atTop,
      0≤C/(g:ℝ)^((1:ℝ)/4) ∧ C/(g:ℝ)^((1:ℝ)/4)≤C/(g:ℝ)^((1:ℝ)/4) :=
    Eventually.of_forall fun _ => ⟨by positivity,le_rfl⟩
  exact wp_moving_large_gap_moments_of_actual_catalogue
    A B W D T AC Cuts MI FF hs03 hG Q S R b FS BG J PC n hc hclog
    (originalMomentCatalogue AC Cuts W n) (original_moment_catalogue_geometry AC Cuts W n hc hclog)
    (fun g => C/(g:ℝ)^((1:ℝ)/4)) C (1/4) hC.le (by norm_num) (by norm_num) hRate
    (original_moment_catalogue_windows AC Cuts W n hc hclog) hDiscard

set_option maxHeartbeats 0 in
-- The fractional moments combine the original WP law with its probability tail bound.
/-- The literal (16.8)–(16.10) normalizations and the two variance and
probability consequences, all for the original actual WP gap. -/
theorem wp_moving_gap_moments_16_8_10
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    (∀ p : ℝ, 0<p → p<1 → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^(2*p)) atTop
        (𝓝 (edgeIntensityConstant^p*Real.Gamma (1-p)))) ∧
    (∃ E₀ : ℝ, 0<E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g-(c g)^2/(4*Real.pi^2)*Real.log (1/c g)|≤E₀*(c g)^2) ∧
    (∀ p : ℝ, 1<p → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p)))) ∧
    (0<K₂ ∧ Tendsto (fun g => variance (E g) (wpProbability G g (n g))/(K₂*(c g)^2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
        (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0)) := by
  let c (g : ℕ) := cuspScale g (n g)
  let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
  obtain ⟨hp,hlog⟩ := original_moving_log_waist_regime n hc hclog
  have hN := weak_moving_cusps_tendsto n hp hlog
  obtain ⟨⟨K,hK,hFirst⟩,hHigh,hVar⟩ := wp_moving_large_gap_moments_of_original_catalogue
    A B W D T AC Cuts RG MI FF hs03 hG Q S R b FS BG J PC n hc hclog
  refine ⟨?_,⟨K,hK,?_⟩,hHigh,hVar⟩
  · intro p hp₀ hp₁
    have h := wp_moving_fractional_gap_moment_of_original_catalogue
      A B W D T AC Cuts RG MI FF hs03 hG Q S R b FS BG J PC n hc hclog p hp₀ hp₁
    apply h.congr'
    filter_upwards [hp,hN.eventually_ge_atTop (1:ℕ),eventually_ge_atTop (2:ℕ)] with g hg hn hg₂
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hE (X : G.Moduli g (n g) (fun _=>0)) : 0≤E g X := by
      apply sub_nonneg.mpr
      rw [positive_cusp_source_gap_eq_firstGap hG Q g (n g) hs (by omega) X]
      exact (WP.V5.Stage1.CriticalActualGap.firstGap_bounds _).2
    change 0<c g at hg
    have hEq (X : G.Moduli g (n g) (fun _=>0)) :
        (E g X/(c g)^2)^p = (E g X)^p/(c g)^(2*p) := by
      rw [Real.div_rpow (hE X) (sq_nonneg _),
        ←Real.rpow_natCast_mul hg.le]
      norm_num
    change (∫ X,(E g X/(c g)^2)^p ∂wpProbability G g (n g)) =
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^(2*p)
    simp only [hEq,integral_div]
  · filter_upwards [hFirst] with g hg
    have hCoeff : edgeIntensityConstant*(c g)^2*Real.log (1/(c g)^2) =
        (c g)^2/(4*Real.pi^2)*Real.log (1/c g) := by
      rw [show (1:ℝ)/(c g)^2=(1/c g)^2 by rw [div_pow,one_pow], Real.log_pow]
      unfold edgeIntensityConstant
      field_simp [Real.pi_ne_zero]
      ring
    simp only [c] at hCoeff
    simpa only [hCoeff] using hg

end WP.V5.Stage1.LiteralCutTransplant
