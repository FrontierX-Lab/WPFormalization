import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.AllocationDefinitions
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EvaluationBridge
open Set

/-- Positive marked coefficients, including the unstable initial zeros for
planar one- and two-marked factors. No stable type is discarded. -/
theorem marked_coefficients (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (a : ℕ) :
    0 ≤ realCoeff (iteratedDeriv p (Phi P g)) a ∧
      (WP.coeff (iteratedDeriv p (Phi P g)) a).im = 0 := by
  have he : WP.coeff (iteratedDeriv p (Phi P g)) a =
      ((shifted P g (List.replicate (a+p) 0) 0 / (a.factorial : ℝ) : ℝ) : ℂ) := by
    rw [WP.coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
      PositiveConvolution.Phi_iteratedDeriv_zero]
    norm_cast
  change 0 ≤ (WP.coeff (iteratedDeriv p (Phi P g)) a).re ∧ _
  rw [he,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_nonneg (shifted_zero_nonneg_nonempty P g (a+p) (by omega)
    0 ⟨le_rfl,y₀_pos⟩) (Nat.cast_nonneg _),rfl⟩

/-- Actual marked disk domination with the planar unstable initial terms
retained; the ordinary positive Taylor theorem is applied to actual Phi. -/
theorem marked_norm_le (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) (z : ℂ) (hz : ‖z‖ ≤ x) :
    ‖iteratedDeriv p (Phi P g) z‖ ≤ markedF P g p x := by
  exact PositiveConvolution.positive_series_circle_norm_le _ x hx.1
    (marked_coefficients P g p hp)
    (fun w hw => marked_generating_hasSum P g p w (hw.trans_lt hx.2)) z hz

/-- The literal finite central polynomial is controlled by its real positive
value, with its original floor and every coefficient unchanged. -/
theorem truncated_norm_le (P : PsiTheory) (h r : ℕ) (hr : 1 ≤ r) (theta x : ℝ)
    (hx : 0 ≤ x) (z : ℂ) (hz : ‖z‖ ≤ x) :
    ‖∑ a ∈ Finset.range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
      WP.coeff (iteratedDeriv r (Phi P h)) a * z^a‖ ≤
        truncatedMarkedF P h r theta x := by
  unfold truncatedMarkedF
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _ha
  have hc := marked_coefficients P h r hr a
  have he : WP.coeff (iteratedDeriv r (Phi P h)) a =
      Complex.ofReal (realCoeff (iteratedDeriv r (Phi P h)) a) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hc.2
  rw [norm_mul,norm_pow,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz a) hc.1

end WP.V5.DenseGeometry.EvaluationBridge
