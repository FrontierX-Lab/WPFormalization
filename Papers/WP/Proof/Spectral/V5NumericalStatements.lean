import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical
import Papers.WP.Proof.Spectral.V5NumericalDefinitions
import Papers.WP.Proof.Spectral.Scalar.CriticalTailDomain
import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialTail
import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialRatio
import Mathlib
import Papers.WP.Proof.Spectral.CriticalDeepAbsorption

/-! Exact numerical statements from v5 critical/moving/sublinear arguments.
No surface, eigenvalue, trace, or model-energy function is manufactured here.
All six original numerical heads now have proved theorem bodies. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set Filter MeasureTheory Real
open scoped Topology

/-- v5 J.29. One eventual threshold works for every admissible cusp count and order. -/
theorem critical_tail_domain (M θ : ℝ) (hM : 1 ≤ M)
    (hθ : 0 < θ) (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℕ in atTop, 3 ≤ g ∧ ∀ n R m : ℕ, 1 ≤ m →
      (n + 1 : ℝ) ≤ M * sqrt g →
      (tailOrder R m : ℝ) ≤ (g : ℝ) ^ θ → CriticalTailDomain g n R m := by
  exact WP.V5.Stage1.CriticalMovingNumerics.critical_tail_domain_proved M θ hM hθ hquarter hsmall

/-- v5 J.33. The scalar prefactor P is homogeneous; its geometric specialization
is P_(b,M), whose tail interpretation is deliberately absent from this statement. -/
theorem critical_deep_chain (g n R m b : ℕ) (P : ℝ)
    (hg : 3 ≤ g) (hm : 1 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m + 2)
    (hP : 0 ≤ P) (hdomain : CriticalTailDomain g n R m) :
    (g : ℝ) ^ (R + 1) * P * (b + 1 : ℝ) ^ n *
        (factorialIndex g n + 1 : ℝ) ^ (2 * b) /
        (Nat.choose (factorialIndex g n) (tailCutoff g n) : ℝ) ≤
      P * exp (WP.V5.Spectral.criticalDeepExponent g (n + 1) (tailOrder R m) -
        (factorialIndex g n : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ∧
    P * exp (WP.V5.Spectral.criticalDeepExponent g (n + 1) (tailOrder R m) -
        (factorialIndex g n : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ≤
      P * exp (WP.V5.Spectral.criticalDeepExponent g (n + 1) (tailOrder R m) -
        (g : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) := by
  exact WP.V5.Stage1.CriticalMovingNumerics.critical_deep_chain_proved g n R m b P hg hm hb hbm hP hdomain

/-- v5 J.34: the two numerical majorants and their common eventual ratio bound.
The geometric tail summation is a different theorem. -/
theorem critical_deep_check (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    Tendsto (WP.V5.Spectral.criticalFirstEnvelope M θ) atTop (𝓝 0) ∧
    Tendsto (WP.V5.Spectral.criticalSecondEnvelope M θ) atTop (𝓝 (2 * M ^ 2 * θ)) ∧
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ, 1 ≤ s → s ≤ M * sqrt g →
      1 ≤ t → t ≤ g ^ θ →
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) ≤
        WP.V5.Spectral.criticalFirstEnvelope M θ g +
          WP.V5.Spectral.criticalSecondEnvelope M θ g ∧
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) < 1 / 128 := by
  have hM0 : 0 < M := by linarith
  refine ⟨WP.V5.Spectral.criticalFirstEnvelope_tendsto M θ (by linarith),
    WP.V5.Spectral.criticalSecondEnvelope_tendsto M θ, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    WP.V5.Spectral.critical_deep_absorption M θ hM0 hθ hquarter hsmall] with g hg habs
  intro s t hs hsM ht htg
  refine ⟨WP.V5.Spectral.critical_uniform_ratio_bound M θ hg hM0 hθ.le hs hsM ht htg, ?_⟩
  apply (div_lt_iff₀ (mul_pos (by linarith : 0 < g)
    (WP.V5.Spectral.critical_log_pos hs))).mpr
  have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * s)).mp
    (habs s t hs hsM ht htg)
  nlinarith


/-- Numerical part of K.17 only; this is not the operator or support-area assertion. -/
theorem edge_radius_numerical (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g) * log g) atTop atTop) :
    Tendsto (fun g => edgeGoodRadius g (cuspScale g (n g)) / log g) atTop (𝓝 0) ∧
    Tendsto (fun g => cuspScale g (n g) * edgeRadius g (cuspScale g (n g)))
      atTop atTop := by
  exact WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hlog

/-- Appendix S, Step 3, including the full convolution and all capped-root sectors.
For stable integer h_i=z_i+1, Gamma(h_i)=z_i!, so no Gamma convention is changed. -/
theorem sublinear_factorial_tail :
    (∀ w K : ℕ, 1 ≤ w → factorialConvolution w K ≤ 3 ^ (w - 1) * (K.factorial : ℝ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w K q : ℕ, 1 ≤ w → 1 ≤ q → q ≤ K / 4 →
      q ≤ K / w → factorialOutsideMaximum w K q ≤
        C ^ w * w * (q.factorial : ℝ) * ((K - q).factorial : ℝ) := by
  exact WP.V5.Stage1.CriticalMovingNumerics.sublinear_factorial_tail_proved

/-- Factorial-ratio component after the source's genus domain has supplied the
necessary index range. The domain derivation is not hidden in this helper. -/
theorem sublinear_factorial_ratio_component (g Δ j : ℕ)
    (hg : 2 ≤ g) (hsmall : Δ + j ≤ g - 2) :
    (((2 * g - 2 - Δ - j).factorial : ℝ) / ((2 * g - 2).factorial : ℝ)) ≤
      (g : ℝ) ^ (-(Δ + j : ℕ) : ℤ) := by
  exact sublinear_factorial_ratio_component_proved g Δ j hg hsmall

end WP.V5.Task2.CriticalMoving
