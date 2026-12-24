import Papers.WP.Proof.Analysis.V5Foundations.ActualInitialHComplete
import Papers.WP.Proof.Analysis.V5Foundations.ActualLogarithmRecurrences
import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicRealZeros
import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicCircleRate
import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicIdentity
import Papers.WP.Proof.Analysis.V5Foundations.ActualDensityDerivatives
import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Statements.Parameter
import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.Analysis.ComplexCharacteristic
import Papers.WP.Proof.Analysis.HKernelUniform
import Papers.WP.Proof.Analysis.KernelMomentBounds
import Papers.WP.Proof.Analysis.KKernelPositivity
import Papers.WP.Proof.Analysis.DeformedRealZeros

/-! Faithful missing analytic statement proposals for v5 Task2.
Only theorems are temporarily admitted. All functions below are the actual
factorial-series kernels already defined in the project. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Filter Asymptotics Set MeasureTheory
open scoped Topology BigOperators

/-- Blueprint v5:eq:P7. This is the finite positive H-logarithm recurrence,
including every ordered composition and its factorial coefficient. -/
theorem h_logarithm_positive_recurrence (Y : ℂ) (hY : ‖Y‖ < y₀)
    (m : ℕ) (hm : 1 ≤ m) :
    deriv (logKernelCoeff m) Y = (2*(m:ℂ)+5)*logKernelCoeff (m+1) Y +
      3 * ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,
          ∏ i, logKernelCoeff (a i).val Y) / (k.factorial : ℂ) := by
  exact WP.V5.FoundationsLogRecurrenceProof.h_logarithm_positive_recurrence_proved Y hY m hm

/-- Blueprint v5:eq:P8, with the K logarithm and its distinct coefficient. -/
theorem k_logarithm_positive_recurrence (Y : ℂ) (hY : ‖Y‖ < y₀)
    (m : ℕ) (hm : 1 ≤ m) :
    deriv (WP.Analysis.logKCoeff m) Y =
      (2*(m:ℂ)+3)*WP.Analysis.logKCoeff (m+1) Y +
      ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,
          ∏ i, WP.Analysis.logKCoeff (a i).val Y) / (k.factorial : ℂ) := by
  exact WP.V5.FoundationsLogRecurrenceProof.k_logarithm_positive_recurrence_proved Y hY m hm

/-- Blueprint v5:claim:H0-positive-simple-zeros. The removable value at z=0
is already H_zero; the displayed trigonometric formula is used away from zero.
The zeros are counted once because the theorem also asserts simplicity. -/
theorem initial_h_zero_product :
    (∀ z : ℂ, z ≠ 0 → H 0 z =
      3*(Complex.sin (Complex.sqrt (2*z)) -
        Complex.sqrt (2*z)*Complex.cos (Complex.sqrt (2*z))) /
          (Complex.sqrt (2*z))^3) ∧
    ∃ roots : ℕ → ℝ, StrictMono roots ∧ (∀ j, 0 < roots j) ∧
      (∀ z : ℂ, H 0 z = 0 ↔ ∃ j, z = (roots j : ℂ)) ∧
      (∀ j, deriv (H 0) (roots j) ≠ 0) ∧
      (∀ z : ℂ, HasProd (fun j => 1-z/(roots j : ℂ)) (H 0 z)) ∧
      (∀ m : ℕ, 1 ≤ m →
        HasSum (fun j => (roots j)⁻¹^m) ((m:ℝ)*(logKernelCoeff m 0).re) ∧
        0 < (logKernelCoeff m 0).re) := by
  exact WP.V5.FoundationsInitialHProof.initial_h_zero_product_proved

/-- Blueprint v5:eq:P4. Exact source quotient rate, uniformly in the whole
closed deformation interval and on every sufficiently large comparison circle.
The denominator is the entire sinc function, not a chosen square-root branch. -/
theorem characteristic_large_circle_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ Y ∈ Icc (0:ℝ) y₀, ∀ t : ℂ,
        ‖t‖ = ((N:ℝ)+1/2)*Real.pi →
        ‖K Y ((t^2-4*Y)/2) / K 0 (t^2/2) - 1‖ ≤ C/(N:ℝ) := by
  exact WP.V5.FoundationsCharacteristicRateProof.characteristic_large_circle_rate_proved

/-- Blueprint v5:claim:K-real-zero-count. This specifies the first root,
the two simple roots in each subsequent positive sine interval, and the
absence of other positive characteristic roots. -/
theorem characteristic_real_zero_count (Y : ℝ) (hY : Y ∈ Ioo 0 y₀) :
    (∃! t : ℝ, t ∈ Ioo (2*Real.sqrt Y) Real.pi ∧
      K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∃! t : ℝ, t ∈ Ioo (2*(j:ℝ)*Real.pi) ((2*(j:ℝ)+1/2)*Real.pi) ∧
        K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0) ∧
      (∃! t : ℝ, t ∈ Ioo ((2*(j:ℝ)+1/2)*Real.pi) ((2*(j:ℝ)+1)*Real.pi) ∧
        K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0)) ∧
    (∀ t : ℝ, 2*Real.sqrt Y < t → K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0 →
      deriv (fun s : ℝ => (K Y (((s^2-4*Y)/2:ℝ):ℂ)).re) t ≠ 0 ∧
      (t < Real.pi ∨ ∃ j : ℕ, 1 ≤ j ∧
        t ∈ Ioo (2*(j:ℝ)*Real.pi) ((2*(j:ℝ)+1)*Real.pi))) ∧
    (∀ z : ℝ, z ≤ 0 → K Y z ≠ 0) := by
  exact WP.V5.FoundationsCharacteristicZerosProof.characteristic_real_zero_count_proved Y hY

/-- Blueprint v5:eq:SP12. Complete quantitative derivative comparison at the
actual stationary branch, including the integral Q2. -/
theorem density_derivative_comparison (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    let Q₂ := ∫ s : ℝ in (0)..1, s^2*a (T Y-Delta Y*s^2)
    0 < Q₂ ∧ deriv J Y = (1-deriv T Y)*Q₂ ∧
      deriv J Y ≤ 2*a Y/3 ∧
      deriv beta Y = (a Y*J Y-XR Y*deriv J Y)/(J Y)^2 ∧
      a Y/(3*J Y) ≤ deriv beta Y ∧ 0 < deriv beta Y := by
  exact WP.V5.FoundationsDensityProof.density_derivative_comparison_proved Y hY


/-- Blueprint v5:eq:P3. The branch t sqrt(1-4u/t²) is asymptotic to t,
and the domain excludes exactly the real characteristic branch segment. -/
theorem characteristic_identity_off_segment (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (t : ℂ)
    (ht : ¬ (t.im = 0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y))) :
    t*WP.Analysis.characteristicRoot t Y*K Y ((t^2-4*Y)/2) = Complex.sin t -
      2*(∫ u : ℝ in (0)..Y, deriv X u/(t*WP.Analysis.characteristicRoot t u)) := by
  exact WP.V5.FoundationsCharacteristicProof.characteristic_identity_off_segment_proved Y hY t ht

end WP.V5.Task2.Foundations
