import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# The real Binet kernel

The elementary bounds `0 ≤ gammaBinetKernel t ≤ 1/12` hold for all positive
`t`. They are proved by repeated differentiation of explicit exponential
polynomials and do not assume any Gamma or Binet formula.
-/

noncomputable section
namespace WP.Analysis
open Real Set

/-- The classical Binet kernel, with the divisions interpreted in the real field. -/
def gammaBinetKernel (t : ℝ) : ℝ :=
  (1 / (exp t - 1) - 1 / t + 1 / 2) / t

private theorem nonneg_of_nonneg_derivative (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (h0 : 0 ≤ f 0)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => hg t (interior_subset ht))
  exact h0.trans (hm (by simp) ht ht)

private theorem binet_lower_numerator_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ exp t * (t - 2) + t + 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ exp t * (t - 1) + 1 := by
    apply nonneg_of_nonneg_derivative _ (fun t => t * exp t)
    · intro t
      convert ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id' t).sub_const 1)).add_const 1
        using 1; ring
    · norm_num
    · intro t ht
      positivity
  apply nonneg_of_nonneg_derivative _ (fun t => exp t * (t - 1) + 1) _ _ h1 t ht
  · intro t
    convert (((Real.hasDerivAt_exp t).mul ((hasDerivAt_id' t).sub_const 2)).add
      (hasDerivAt_id' t)).add_const 2 using 1; ring
  · norm_num

private theorem binet_upper_numerator_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ exp t * (t ^ 2 - 6 * t + 12) - (t ^ 2 + 6 * t + 12) := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ exp t * (t ^ 2 - 2 * t + 2) - 2 := by
    apply nonneg_of_nonneg_derivative _ (fun t => t ^ 2 * exp t)
    · intro t
      convert ((Real.hasDerivAt_exp t).mul
        ((((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul 2)).add_const 2)).sub_const 2
        using 1; dsimp; ring
    · norm_num
    · intro t _
      positivity
  have h1 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ exp t * (t ^ 2 - 4 * t + 6) - (2 * t + 6) := by
    apply nonneg_of_nonneg_derivative _ (fun t => exp t * (t ^ 2 - 2 * t + 2) - 2) _ _ h2
    · intro t
      convert ((Real.hasDerivAt_exp t).mul
        ((((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul 4)).add_const 6)).sub
          (((hasDerivAt_id' t).const_mul 2).add_const 6) using 1; dsimp; ring
    · norm_num
  apply nonneg_of_nonneg_derivative _
    (fun t => exp t * (t ^ 2 - 4 * t + 6) - (2 * t + 6)) _ _ h1 t ht
  · intro t
    convert ((Real.hasDerivAt_exp t).mul
      ((((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul 6)).add_const 12)).sub
        ((((hasDerivAt_id' t).pow 2).add ((hasDerivAt_id' t).const_mul 6)).add_const 12)
      using 1; dsimp; ring
  · norm_num

/-- Positivity of the Binet kernel on the positive real axis. -/
theorem gammaBinetKernel_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ gammaBinetKernel t := by
  have he : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have h := binet_lower_numerator_nonneg t ht.le
  have hid : gammaBinetKernel t =
      (exp t * (t - 2) + t + 2) / (2 * t ^ 2 * (exp t - 1)) := by
    unfold gammaBinetKernel
    field_simp
    ring
  rw [hid]
  exact div_nonneg h (by positivity)

/-- The sharp first Bernoulli bound for the positive-real Binet kernel. -/
theorem gammaBinetKernel_le_one_div_twelve (t : ℝ) (ht : 0 < t) :
    gammaBinetKernel t ≤ 1 / 12 := by
  have he : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have h := binet_upper_numerator_nonneg t ht.le
  have hid : 1 / 12 - gammaBinetKernel t =
      (exp t * (t ^ 2 - 6 * t + 12) - (t ^ 2 + 6 * t + 12)) /
        (12 * t ^ 2 * (exp t - 1)) := by
    unfold gammaBinetKernel
    field_simp
    ring
  have : 0 ≤ 1 / 12 - gammaBinetKernel t := by
    rw [hid]
    exact div_nonneg h (by positivity)
  linarith

/-- Absolute first Bernoulli bound for use under the Laplace integral. -/
theorem abs_gammaBinetKernel_le_one_div_twelve (t : ℝ) (ht : 0 < t) :
    |gammaBinetKernel t| ≤ 1 / 12 := by
  rw [abs_of_nonneg (gammaBinetKernel_nonneg t ht)]
  exact gammaBinetKernel_le_one_div_twelve t ht

end WP.Analysis
