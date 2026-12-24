import Papers.WP.Proof.Tight.V5CoefficientIdentities
import Papers.WP.Proof.V5.ShortCurves.Stage1.ScalarNormalizations
import Papers.WP.Proof.V5.ShortCurves.Stage1.PantsIntensityLower

/-! Complete public body adapters, with types checked against the original
canonical statements by the private kernel audit. -/
noncomputable section
open Set
namespace WP.V5.Stage1.ShortTight
open WP.V5.Task2.ShortCurves

theorem tight_coefficient_identities_exactTypeAdapter (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (f : ℂ → ℂ) (_hf : AnalyticOnNhd ℂ f (Metric.ball 0 WP.xCritical))
    (_hc : ∀ j, 0 ≤ WP.realCoeff f j ∧ (WP.coeff f j).im = 0)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) WP.xCritical) (hfx : 0 < (f (x : ℂ)).re) :
    (∀ n : ℕ, 1 ≤ n →
      WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
        ((n : ℝ) / x) * ((f (x : ℂ)).re / WP.markedF P g 1 x) *
          (tiltedCoefficientMass f n x /
            tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi P g)) (n - 1) x)) ∧
    (∀ n : ℕ,
      WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
        ((f (x : ℂ)).re / WP.markedF P g 0 x) *
          (tiltedCoefficientMass f n x / tiltedCoefficientMass (WP.Phi P g) n x)) := by
  exact tight_coefficient_identities_proved P g hg f _hf _hc x hx hfx

theorem gamma_profile_convolution_exactTypeAdapter :
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ →
      (∑ a ∈ Finset.Icc 1 (ℓ - 1),
        WP.TightSeparating.gammaWeight a * WP.TightSeparating.gammaWeight (ℓ - a)) ≤
        C * WP.TightSeparating.gammaWeight (ℓ - 1)) ∧
    (∀ Q : ℕ, 1 ≤ Q → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      WP.TightSeparating.gammaAllocation Q N ≤
        C * WP.TightSeparating.gammaWeight (N + 1)) := by
  exact gamma_profile_convolution_proved

theorem pants_intensity_per_complexity_lower_exactTypeAdapter (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
      ∀ n : ℕ, (g : ℝ) ≤ a * n →
        c ≤ WP.pantsScale g n / (2 * (g : ℝ) + (n : ℝ) - 2) := by
  exact pants_intensity_per_complexity_lower_proved a ha

theorem tight_scale_zero_exactTypeAdapter : WP.tightScale 0 = 1 :=
  tight_scale_zero_proved

end WP.V5.Stage1.ShortTight
