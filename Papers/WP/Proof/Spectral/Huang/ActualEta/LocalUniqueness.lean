import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! A small measure-uniqueness step: smooth tests on an open set identify
finite measures concentrated there. Applied later only away from x=1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualEta
open MeasureTheory Set Filter
open scoped _root_.Topology ENNReal

lemma finite_measure_eq_of_smooth_tests_on (U : Set ℝ) (hU : IsOpen U)
    (mu nu : Measure ℝ) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hmu : mu Uᶜ=0) (hnu : nu Uᶜ=0)
    (htests : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ U → (∫ x, g x ∂mu)=(∫ x, g x ∂nu)) : mu=nu := by
  let rho : Measure ℝ := mu+nu
  have hmr : mu ≪ rho := by
    intro s hs
    change mu s+nu s=0 at hs
    exact (add_eq_zero.mp hs).1
  have hnr : nu ≪ rho := by
    intro s hs
    change mu s+nu s=0 at hs
    exact (add_eq_zero.mp hs).2
  have hf : Integrable (fun x => (mu.rnDeriv rho x).toReal) rho := Measure.integrable_toReal_rnDeriv
  have hg : Integrable (fun x => (nu.rnDeriv rho x).toReal) rho := Measure.integrable_toReal_rnDeriv
  have hz : ∀ᵐ x ∂rho, x ∈ U → (mu.rnDeriv rho x).toReal-(nu.rnDeriv rho x).toReal=0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hf.sub hg).locallyIntegrable.locallyIntegrableOn U)
    intro phi hphi hc hs
    have hi1 := hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hphi.continuous hc
    have hi2 := hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hphi.continuous hc
    simp only [smul_eq_mul] at hi1 hi2
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    rw [integral_sub hi1 hi2,sub_eq_zero]
    calc
      _ = ∫ x, phi x ∂mu := by simpa only [mul_comm] using (integral_toReal_rnDeriv_mul hmr (f := phi))
      _ = ∫ x, phi x ∂nu := htests phi hphi hc hs
      _ = _ := by simpa only [mul_comm] using (integral_toReal_rnDeriv_mul hnr (f := phi)).symm
  have haU : ∀ᵐ x ∂rho, x ∈ U := by
    apply ae_iff.mpr
    change mu Uᶜ+nu Uᶜ=0
    rw [hmu,hnu,zero_add]
  have heq : mu.rnDeriv rho =ᵐ[rho] nu.rnDeriv rho := by
    filter_upwards [hz,haU,Measure.rnDeriv_ne_top mu rho,Measure.rnDeriv_ne_top nu rho] with x hx hxU hm hn
    exact (ENNReal.toReal_eq_toReal_iff' hm hn).mp (sub_eq_zero.mp (hx hxU))
  calc
    mu = rho.withDensity (mu.rnDeriv rho) := (Measure.withDensity_rnDeriv_eq mu rho hmr).symm
    _ = rho.withDensity (nu.rnDeriv rho) := withDensity_congr_ae heq
    _ = nu := Measure.withDensity_rnDeriv_eq nu rho hnr

end WP.V5.Spectral.ActualEta
