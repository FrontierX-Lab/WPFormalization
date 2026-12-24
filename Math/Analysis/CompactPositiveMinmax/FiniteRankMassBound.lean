import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Bessel's inequality bounds the number of orthogonal states captured by a
finite-dimensional mass observation. -/

noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace

namespace WP.Analysis.CompactMinmax

/-- A bounded finite-dimensional observation that captures at least `a^2`
of each member's mass controls the size of an original orthonormal family. -/
theorem orthonormal_card_mul_le_finrank_of_norm_le
    {𝕜 H V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [Fintype ι] (u : ι → H) (hu : Orthonormal 𝕜 u)
    (L : H →L[𝕜] V) (a : ℝ) (ha : 0 ≤ a) (hL : ∀ i, a ≤ ‖L (u i)‖) :
    (Fintype.card ι : ℝ) * a^2 ≤ (Module.finrank 𝕜 V : ℝ) * ‖L‖^2 := by
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let b := stdOrthonormalBasis 𝕜 V
  let Lstar := ContinuousLinearMap.adjoint L
  have hAdj (j : Fin (Module.finrank 𝕜 V)) : ‖Lstar (b j)‖ ≤ ‖L‖ := by
    calc
      _ ≤ ‖Lstar‖ * ‖b j‖ := Lstar.le_opNorm _
      _ = ‖L‖ := by
        rw [b.orthonormal.norm_eq_one j, mul_one,
          show ‖Lstar‖ = ‖L‖ from ContinuousLinearMap.adjoint.norm_map L]
  calc
    _ = ∑ _ : ι, a^2 := by simp
    _ ≤ ∑ i : ι, ‖L (u i)‖^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ ha (hL i) 2
    _ = ∑ i : ι, ∑ j : Fin (Module.finrank 𝕜 V), ‖⟪L (u i), b j⟫_𝕜‖^2 := by
      exact Finset.sum_congr rfl fun i _ => (b.sum_sq_norm_inner_left (L (u i))).symm
    _ = ∑ j : Fin (Module.finrank 𝕜 V), ∑ i : ι, ‖⟪u i, Lstar (b j)⟫_𝕜‖^2 := by
      rw [Finset.sum_comm]
      simp only [Lstar, L.adjoint_inner_right]
    _ ≤ ∑ j : Fin (Module.finrank 𝕜 V), ‖Lstar (b j)‖^2 := by
      exact Finset.sum_le_sum fun j _ => hu.sum_inner_products_le (Lstar (b j))
    _ ≤ ∑ _ : Fin (Module.finrank 𝕜 V), ‖L‖^2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hAdj j) 2
    _ = _ := by simp

end WP.Analysis.CompactMinmax
