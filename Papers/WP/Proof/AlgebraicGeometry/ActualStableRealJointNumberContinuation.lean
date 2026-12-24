import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberMonomial

/-! The signed numerical continuation recovers the entire physical one-mark polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)

open Polynomial

local notation "N" => WP.dimension g 1
local notation "α" => (2 * Real.pi ^ 2)

def continuation (g : ℕ) : ℝ[X] :=
  C ((4:ℝ)^WP.dimension g 1) * ∑ d ∈ Finset.range (WP.dimension g 1 + 1),
    C (normalized P g [d] 0) * mono d

theorem continuation_degree (g : ℕ) : (continuation P g).natDegree ≤ WP.dimension g 1 := by
  unfold continuation
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
  exact fun d hd => (natDegree_C_mul_le _ _).trans
    ((mono_degree d).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

include h in
theorem continuation_zero : (continuation P g).eval 0 = 0 := by
  rw [continuation, eval_mul, eval_C, eval_finsetSum]
  refine Eq.trans ?_ (mul_zero ((4:ℝ)^(N)))
  refine congrArg ((4:ℝ)^(N) * ·) (Eq.trans ?_ (collapse P h))
  exact Finset.sum_congr rfl fun d _ => by rw [eval_mul, eval_C, mono_zero, mul_comm]

theorem continuation_point (g : ℕ) (L : Fin 1 → ℝ) :
    (continuation P g).eval ((α) + L 0 ^ 2/2) = boundaryVolumeModel P g 1 L := by
  rw [continuation, eval_mul, eval_C, eval_finsetSum, Finset.mul_sum, boundaryVolumeModel]
  symm
  refine Finset.sum_bij' (fun d _ => d 0) (fun n _ _ => n) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [WP.mem_degreeTuples_iff, Fin.sum_univ_one] at hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  · intro d hd
    rw [WP.mem_degreeTuples_iff, Fin.sum_univ_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  · intro d _
    funext i
    exact congrArg d (Subsingleton.elim (0 : Fin 1) i)
  · intro d _
    rfl
  · intro d _
    rw [Fin.prod_univ_one, mixedBracket_eq_scaled_normalized_zero, eval_mul, eval_C,
      mono_length]
    simp [List.ofFn_succ, mul_assoc]

theorem closed_model (g : ℕ) :
    boundaryVolumeModel P g 0 0 = (4:ℝ)^WP.dimension g 0 * normalized P g [] 0 := by
  have h₀ : (0 : Fin 0 → ℕ) ∈ degreeTuples g 0 := by simp [WP.mem_degreeTuples_iff]
  rw [boundaryVolumeModel, Finset.sum_eq_single_of_mem 0 h₀]
  · simp [mixedBracket_eq_scaled_normalized_zero]
  exact fun d _ hd => (hd (Subsingleton.elim _ _)).elim

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
