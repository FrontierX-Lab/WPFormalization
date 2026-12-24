import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

/-! Both exact source tight coefficient identities, including zero coefficients
and the undifferentiated n=0 branch. Only the unmarked parent is differentiated;
the arbitrary numerator f and its physical parameters are held fixed. -/

noncomputable section
namespace WP.V5.Stage1.ShortTight
open Set WP.V5.Task2.ShortCurves

lemma coefficient_derivative_at_pred (P : WP.PsiTheory) (g n : ℕ) (hn : 1 ≤ n) :
    WP.realCoeff (iteratedDeriv 1 (WP.Phi P g)) (n - 1) =
      (n : ℝ) * WP.realCoeff (WP.Phi P g) n := by
  rw [iteratedDeriv_one, WP.TightConnected.connected_realCoeff_deriv]
  have he : n - 1 + 1 = n := by omega
  have hr : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast he
  rw [he, hr]

/-- The derivative identity itself requires no lower bound on the denominator
coefficient: when that coefficient is zero both totalized ratios are zero. -/
lemma tight_coefficient_derivative_identity (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (f : ℂ → ℂ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) WP.xCritical)
    (hfx : 0 < (f (x : ℂ)).re) (n : ℕ) (hn : 1 ≤ n) :
    WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
      ((n : ℝ) / x) * ((f (x : ℂ)).re / WP.markedF P g 1 x) *
        (tiltedCoefficientMass f n x /
          tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi P g)) (n - 1) x) := by
  have hF : WP.markedF P g 1 x ≠ 0 :=
    (WP.markedF_positive_cusp_weight P g 1 (by omega)
      (by unfold WP.Stable; omega) x ⟨hx.1.le, hx.2⟩).ne'
  have hc := coefficient_derivative_at_pred P g n hn
  by_cases hc0 : WP.realCoeff (WP.Phi P g) n = 0
  · unfold tiltedCoefficientMass
    rw [hc, hc0]
    simp only [div_zero, mul_zero, zero_mul, zero_div]
  · have hxp : x ^ (n - 1) ≠ 0 := pow_ne_zero _ hx.1.ne'
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hxpow : x ^ n = x ^ (n - 1) * x := by
      rw [← pow_succ]
      congr 1
      omega
    unfold tiltedCoefficientMass
    rw [hc, hxpow]
    change _ = ((n : ℝ) / x) * ((f (x : ℂ)).re / WP.markedF P g 1 x) *
      ((WP.realCoeff f n * (x ^ (n - 1) * x) / (f (x : ℂ)).re) /
        ((n : ℝ) * WP.realCoeff (WP.Phi P g) n * x ^ (n - 1) /
          WP.markedF P g 1 x))
    field_simp [hF, hfx.ne', hc0, hxp, hnp, hx.1.ne']

lemma tight_coefficient_unmarked_identity (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (f : ℂ → ℂ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) WP.xCritical)
    (hfx : 0 < (f (x : ℂ)).re) (n : ℕ) :
    WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
      ((f (x : ℂ)).re / WP.markedF P g 0 x) *
        (tiltedCoefficientMass f n x / tiltedCoefficientMass (WP.Phi P g) n x) := by
  have hF : WP.markedF P g 0 x ≠ 0 :=
    (unmarked_cusp_positive P g hg x ⟨hx.1.le, hx.2⟩).ne'
  by_cases hc0 : WP.realCoeff (WP.Phi P g) n = 0
  · simp [tiltedCoefficientMass, hc0]
  · have hxp : x ^ n ≠ 0 := pow_ne_zero _ hx.1.ne'
    unfold tiltedCoefficientMass
    change _ = ((f (x : ℂ)).re / WP.markedF P g 0 x) *
      ((WP.realCoeff f n * x ^ n / (f (x : ℂ)).re) /
        (WP.realCoeff (WP.Phi P g) n * x ^ n / WP.markedF P g 0 x))
    field_simp [hF, hfx.ne', hc0, hxp]

/-- The complete unchanged public target. The analytic/nonnegative coefficient
hypotheses of the original arbitrary numerator remain in the exact full type. -/
theorem tight_coefficient_identities_proved (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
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
  exact ⟨fun n hn => tight_coefficient_derivative_identity P g hg f x hx hfx n hn,
    fun n => tight_coefficient_unmarked_identity P g hg f x hx hfx n⟩

end WP.V5.Stage1.ShortTight
