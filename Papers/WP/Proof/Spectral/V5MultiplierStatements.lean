import Papers.WP.Proof.Spectral.Chebyshev.Definitions
import Papers.WP.Proof.External.SmoothChebyshevApproximation
import Papers.WP.Proof.Spectral.MonomialCoefficients.IntervalNorm
import Mathlib
import Papers.WP.Proof.Spectral.HuangMultiplierDefinitions
import Papers.WP.Proof.Spectral.MultiplierProperties.RealFourier

/-! The actual scalar multiplier and Chebyshev truncation, rather than arbitrary
trace functions. All fields below are ordinary test-function admissibility
conditions from the source. No geometric or spectral conclusion is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Polynomial
open scoped Topology

namespace HuangMultiplier

/-- The properties asserted alongside the ordinary multiplier definition.
This theorem follows from the actual convolution and Fourier definitions. -/
theorem properties (b : HuangMultiplier) :
    ContDiff ℝ (⊤ : ℕ∞) b.h ∧ Function.Even b.h ∧ (∀ u, 0 ≤ b.h u) ∧
    (∀ τ : ℝ, b.f (Complex.I * (τ : ℂ)) = (b.imaginaryValue τ : ℂ)) ∧
    (∀ r : ℝ, (b.f (r : ℂ)).im = 0 ∧ 0 ≤ (b.f (r : ℂ)).re ∧
      (b.f (r : ℂ)).re ≤ 1) ∧
    StrictMonoOn b.imaginaryValue (Ioi 0) ∧ 1 < b.endpoint := by
  exact WP.V5.Spectral.MultiplierProperties.properties_proved b

/-- Positive convolution powers; index zero is excluded from H_p by p(0)=0. -/
def positiveConvolution (b : HuangMultiplier) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => b.h
  | j + 2 => fun u => ∫ v, b.h v * positiveConvolution b (j + 1) (u - v)

def polynomialTest (b : HuangMultiplier) (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ p.support, p.coeff j * b.positiveConvolution j u

/-- Huang's literal leading orbital functional, including all positive repeats.
This scalar integral supplies no actual-surface orbital expectation. -/
def leadingOrbital (H : ℝ → ℝ) : ℝ :=
  ∫ ℓ in Ioi (0 : ℝ), ∑' j : ℕ,
    2 * Real.sinh (ℓ / 2) ^ 2 / Real.sinh (((j + 1 : ℕ) : ℝ) * ℓ / 2) *
      H (((j + 1 : ℕ) : ℝ) * ℓ)

/-- Supremum of the source quotient norm; no trace is involved. -/
def polynomialNorm (b : HuangMultiplier) (p : Polynomial ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x ∈ Icc 0 b.endpoint, v = |p.divX.eval x|}

/-- Scalar part (a) of J.8, not the unimplemented canonical coefficient bound (b). -/
theorem monomial_coefficient_conversion (b : HuangMultiplier) (Q : ℕ)
    (hQ : 1 ≤ Q) (p : Polynomial ℝ) (hp : p.coeff 0 = 0) (hdeg : p.natDegree ≤ Q) :
    (∑ j ∈ Finset.Icc 1 Q, |p.coeff j|) ≤ 7 ^ Q * b.polynomialNorm p := by
  simpa only [polynomialNorm] using
    WP.V5.Spectral.MonomialCoefficients.interval_monomial_coefficient_conversion
      b.endpoint (WP.V5.Spectral.MultiplierProperties.endpoint_gt_one b) Q p hdeg

end HuangMultiplier

/-- The independent smooth approximation primitive from the source coefficient
argument. C may depend on the interval and fixed derivative orders only. -/
theorem smooth_chebyshev_approximation (a : ℝ) (ha : 0 < a) (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → ∀ Q : ℕ, 1 ≤ Q →
      compactDerivativeNorm a m
          (fun x => (shiftedChebyshevTruncation a ξ Q).eval x - ξ x) ≤
        C * (Q : ℝ) ^ (-(K : ℤ)) * compactDerivativeNorm a (K + 2 * m + 2) ξ := by
  exact WP.V5.Spectral.Chebyshev.Classical.smooth_chebyshev_approximation a ha K m

/-- Derivative-bound part of K.2 for arbitrary ordinary test families. Its
geometric choice psi_c and the g-dependent subpower conclusion remain separate. -/
theorem moving_chebyshev_bound (a : ℝ) (ha : 0 < a)
    (ξ : ℝ → ℝ → ℝ) (M : ℕ → ℝ)
    (hsmooth : ∀ c ∈ Ioc (0 : ℝ) 1, ContDiff ℝ (⊤ : ℕ∞) (ξ c))
    (hbound : ∀ r c, c ∈ Ioc (0 : ℝ) 1 →
      compactDerivativeNorm a r (ξ c) ≤ M r * c ^ (-(2 * r : ℕ) : ℤ)) (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Ioc (0 : ℝ) 1, ∀ Q : ℕ, 1 ≤ Q →
      compactDerivativeNorm a m
          (fun x => (shiftedChebyshevTruncation a (ξ c) Q).eval x - ξ c x) ≤
        C * (Q : ℝ) ^ (-(K : ℤ)) * c ^ (-(2 * (K + 2 * m + 2) : ℕ) : ℤ) := by
  obtain ⟨C, hC, happrox⟩ := smooth_chebyshev_approximation a ha K m
  refine ⟨C * max (M (K + 2 * m + 2)) 1,
    mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), ?_⟩
  intro c hc Q hQ
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hpowQ : 0 ≤ (Q : ℝ) ^ (-(K : ℤ)) := (zpow_pos hQpos _).le
  have hpowc : 0 ≤ c ^ (-(2 * (K + 2 * m + 2) : ℕ) : ℤ) :=
    (zpow_pos hc.1 _).le
  calc
    _ ≤ C * (Q : ℝ) ^ (-(K : ℤ)) *
        compactDerivativeNorm a (K + 2 * m + 2) (ξ c) :=
      happrox (ξ c) (hsmooth c hc) Q hQ
    _ ≤ C * (Q : ℝ) ^ (-(K : ℤ)) *
        (M (K + 2 * m + 2) * c ^ (-(2 * (K + 2 * m + 2) : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left (hbound (K + 2 * m + 2) c hc) (mul_nonneg hC.le hpowQ)
    _ = C * M (K + 2 * m + 2) * (Q : ℝ) ^ (-(K : ℤ)) *
        c ^ (-(2 * (K + 2 * m + 2) : ℕ) : ℤ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le) hpowQ) hpowc

end WP.V5.Task2.CriticalMoving
