import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.SupportedRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.PositiveTraceLimits

/-! The original supported measures produced by the positive polynomial traces. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof CriticalMeanSource PositiveDensityLimit
open Set MeasureTheory Filter
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (Dsrc : ClassicalBorderedWPSource W A.bordered)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

include Dsrc d in
/-- A fixed-cusp Radon measure, obtained from the actual
constant-removed trace. Its support includes the original endpoint. -/
theorem fixed_cusp_exceptional_radon_of_polynomial_trace (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure AboveOne, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ {x | huangMultiplierA b < x.val} = 0 ∧
      ∀ φ : MultiplierTest, Integrable (fun x : AboveOne => φ x.val) μ ∧
        E.functional n (testQuotient φ) = ∫ x : AboveOne, φ x.val ∂μ := by
  let F := fixed_cusp_functional G H A B W Dsrc b E n hn
  have hF (φ : MultiplierTest) (hφ : ∀ x : ℝ, 0 ≤ φ x) : 0 ≤ F φ := by
    apply fixed_cusp_weighted_positive_of_polynomial_trace G H A B W Dsrc b d E n hn
      (testQuotient φ) (testQuotient_exceptional φ (multiplier_test_exceptional φ))
    intro x hx
    exact div_nonneg (hφ x) hx.1
  exact supported_radon_of_positive_functional b F hF
    (fixed_cusp_functional_zero_of_germ G H A B W Dsrc b E n hn)

include Dsrc d in
/-- Weighted form of the same representation, used for the detector's high part. -/
theorem fixed_cusp_weighted_radon_of_polynomial_trace (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure AboveOne, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ {x | huangMultiplierA b < x.val} = 0 ∧
      ∀ ξ : ℝ → ℝ, ExceptionalTest ξ →
        Integrable (fun x : AboveOne => x.val*ξ x.val) μ ∧
        E.functional n ξ = ∫ x : AboveOne, x.val*ξ x.val ∂μ := by
  obtain ⟨μ,hLoc,hReg,hSupp,hTest⟩ := fixed_cusp_exceptional_radon_of_polynomial_trace G H A B W Dsrc b d E n hn
  refine ⟨μ,hLoc,hReg,hSupp,?_⟩
  intro ξ hξ
  obtain ⟨φ,hφ,hQuot⟩ := exceptional_weighted_test ξ hξ
  have h := hTest φ
  rw [hQuot,hφ] at h
  exact h

include Dsrc d in
/-- The physical spectral source constructs the actual positive measure
η₂ with the canonical weighted second-difference pairing. -/
theorem actual_exceptional_realization_of_polynomial_trace (E : ActualWeightedExtension G H A b) :
    ∃ V : ActualExceptionalRealization G H A b, V.extension = E := by
  let F (n : ℕ) (hn : 1 ≤ n) := fixed_cusp_functional G H A B W Dsrc b E n hn
  let L := F 3 (by decide) - (2 : ℝ) • F 2 (by decide) + F 1 le_rfl
  have hEval (φ : MultiplierTest) : L φ =
      E.functional 3 (testQuotient φ)-2*E.functional 2 (testQuotient φ)+E.functional 1 (testQuotient φ) := by
    rfl
  have hPos (φ : MultiplierTest) (hφ : ∀ x : ℝ, 0 ≤ φ x) : 0 ≤ L φ := by
    rw [hEval]
    exact critical_second_difference_weighted_positive_of_polynomial_trace G H A B W Dsrc b d E (testQuotient φ)
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)) (fun x hx => div_nonneg (hφ x) hx.1)
  have hZero (φ : MultiplierTest)
      (h : ∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) : L φ=0 := by
    have h' (j : ℕ) (hj : 1≤j) : F j hj φ=0 :=
      fixed_cusp_functional_zero_of_germ G H A B W Dsrc b E j hj φ h
    simp [L,h' 1 le_rfl,h' 2 (by decide),h' 3 (by decide)]
  obtain ⟨η,hLoc,hReg,hSupp,hTest⟩ := supported_radon_of_positive_functional b L hPos hZero
  refine ⟨⟨E,η,hLoc,hReg,hSupp,?_⟩,rfl⟩
  intro ξ hξ
  obtain ⟨φ,hφ,hQuot⟩ := exceptional_weighted_test ξ hξ
  have h := hTest φ
  rw [hEval,hQuot,hφ] at h
  exact h

end WP.V5.Spectral.NormalSourceMean
