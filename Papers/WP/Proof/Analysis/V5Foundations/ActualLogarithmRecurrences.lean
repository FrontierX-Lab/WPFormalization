import Papers.WP.Proof.Analysis.V5Foundations.ActualInverseCompositionExpansion
import Papers.WP.Proof.Analysis.KKernelPositivity
/-! The printed finite positive H/K logarithm recurrences on the full
complex parameter disk, with their distinct coefficients and exact factorials. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLogRecurrenceProof
open WP.Analysis WP.V5.Task2.Foundations

theorem h_logarithm_positive_recurrence_proved (Y : ℂ) (hY : ‖Y‖ < y₀)
    (m : ℕ) (hm : 1 ≤ m) :
    deriv (logKernelCoeff m) Y = (2*(m:ℂ)+5)*logKernelCoeff (m+1) Y +
      3 * ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,
          ∏ i, logKernelCoeff (a i).val Y) / (k.factorial : ℂ) := by
  have ha := derivX_ne_zero_of_norm_lt Y hY
  have he := normalized_inverse_composition_tail (H Y) ((H_differentiable Y).analyticAt 0)
    (by rw [H_zero];exact ha) m
  simp only [H_zero] at he
  change deriv X Y*WP.coeff (fun z => (H Y z)⁻¹) (m+1) =
    logKernelCoeff (m+1) Y+
      ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,∏ i,logKernelCoeff (a i).val Y)/(k.factorial:ℂ) at he
  have hd := kernel_log_parameter_deriv Y ha m (by omega)
  linear_combination hd+3*he

theorem k_logarithm_positive_recurrence_proved (Y : ℂ) (hY : ‖Y‖ < y₀)
    (m : ℕ) (hm : 1 ≤ m) :
    deriv (WP.Analysis.logKCoeff m) Y =
      (2*(m:ℂ)+3)*WP.Analysis.logKCoeff (m+1) Y +
      ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,
          ∏ i, WP.Analysis.logKCoeff (a i).val Y) / (k.factorial : ℂ) := by
  have ha := derivX_ne_zero_of_norm_lt Y hY
  have he := normalized_inverse_composition_tail (K Y) ((K_differentiable Y).analyticAt 0)
    (by rw [K_zero];exact ha) m
  simp only [K_zero] at he
  change deriv X Y*WP.coeff (fun z => (K Y z)⁻¹) (m+1) =
    logKCoeff (m+1) Y+
      ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,∏ i,logKCoeff (a i).val Y)/(k.factorial:ℂ) at he
  have hd := k_kernel_log_parameter_deriv Y ha m (by omega)
  linear_combination hd+he

end WP.V5.FoundationsLogRecurrenceProof
