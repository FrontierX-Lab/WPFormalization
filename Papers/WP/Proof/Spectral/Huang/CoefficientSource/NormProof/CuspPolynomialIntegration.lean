import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CoefficientComposite
open Polynomial Finset MeasureTheory Filter

/-- Integral polynomiality in the cusp count needs only the d+1 actual node
integrals. The arbitrary pointwise polynomial representations introduce no
measurability or integrability obligation on selected coefficients. -/
theorem integral_cusp_polynomial_of_node_integrability {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (d : ℕ) (f : ℕ → Y → ℝ)
    (hPoint : ∀ᵐ y ∂μ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ n : ℕ, q.eval (n : ℝ) = f n y)
    (hInt : ∀ j ≤ d, Integrable (f j) μ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ n : ℕ, q.eval (n : ℝ) = ∫ y, f n y ∂μ := by
  let s := range (d + 1)
  let v : ℕ → ℝ := fun j => (j : ℝ)
  have hInj : Set.InjOn v (s : Set ℕ) := fun _ _ _ _ h => Nat.cast_injective h
  have hCard : s.card = d + 1 := Finset.card_range _
  refine ⟨Lagrange.interpolate s v (fun j => ∫ y, f j y ∂μ), ?_, ?_⟩
  · rw [Lagrange.interpolate_apply]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, Lagrange.natDegree_basis hInj hj, hCard]
    omega
  · intro n
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C]
    have hEq : (fun y => f n y) =ᵐ[μ]
        (fun y => ∑ j ∈ s, (Lagrange.basis s v j).eval (n : ℝ) * f j y) := by
      filter_upwards [hPoint] with y hy
      obtain ⟨q, hq, he⟩ := hy
      have hdeg : q.degree < (s.card : WithBot ℕ) := by
        rw [hCard]
        have hh : q.natDegree < d + 1 := by omega
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hh)
      have hInterp := congrArg (Polynomial.eval (n : ℝ)) (Lagrange.eq_interpolate hInj hdeg)
      simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hInterp
      rw [← he n, hInterp]
      apply sum_congr rfl
      intro j _
      rw [he j, mul_comm]
    rw [integral_congr_ae hEq, integral_finsetSum _ (fun j hj => (hInt j (by
      have hj' := mem_range.mp hj
      omega)).const_mul _)]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul, mul_comm]

end WP.V5.Spectral.CoefficientComposite
