import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The true norm of a finite transported graph residual is determined
by its original cross-pairings in the varying quotient Hilbert spaces. -/

noncomputable section
set_option autoImplicit false

open Complex InnerProductSpace Set
open scoped BigOperators ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- Continuous original cross-pairings of finitely many transported
profiles control any finite residual formed with continuous spectral
coefficients, without an identification between the Hilbert spaces. -/
theorem finite_transported_profile_residual_norm_continuousOn {X I : Type*}
    [TopologicalSpace X] [Fintype I] {H : X → Type*} [∀ p, NormedAddCommGroup (H p)]
    [∀ p, InnerProductSpace ℂ (H p)] (B : Set X)
    (w : ∀ p, I → H p) (a : I → X → ℂ)
    (hW : ∀ i j, ContinuousOn (fun p => inner ℂ (w p i) (w p j)) B)
    (hA : ∀ i, ContinuousOn (a i) B) :
    ContinuousOn (fun p => ‖∑ i, a i p • w p i‖) B := by
  let q (p : X) : ℂ := ∑ i, ∑ j, conj (a i p) * (a j p * inner ℂ (w p i) (w p j))
  have hQ : ContinuousOn q B := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (Complex.continuous_conj.comp_continuousOn (hA i)).mul ((hA j).mul (hW i j))
  have hPair (p : X) : inner ℂ (∑ i, a i p • w p i) (∑ i, a i p • w p i) = q p := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left,inner_smul_right]
  have hVal (p : X) : (q p).re = ‖∑ i, a i p • w p i‖ ^ 2 := by
    rw [← hPair]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine (Real.continuous_sqrt.comp_continuousOn (Complex.continuous_re.comp_continuousOn hQ)).congr ?_
  intro p _
  change ‖∑ i, a i p • w p i‖ = Real.sqrt (q p).re
  rw [hVal, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

end WP.V5.Spectral.SchulzeExact
