import Mathlib

noncomputable section
open scoped MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

/-- The actual iterated conjugation sequence used in the small-matrix argument. -/
def conjugateIterate (A B : SL(2, ℝ)) (n : ℕ) : SL(2, ℝ) :=
  Nat.rec B (fun _ C => C * A * C⁻¹) n

theorem conjugateIterate_mem (Γ : Subgroup SL(2, ℝ)) (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (n : ℕ) : conjugateIterate A B n ∈ Γ := by
  induction n with
  | zero => exact hB
  | succ n hn => exact Γ.mul_mem (Γ.mul_mem hn hA) (Γ.inv_mem hn)

/-- Entry formulas for conjugation of an actual diagonal determinant-one matrix. -/
theorem conjugate_diagonal_entries (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) :
    (B * A * B⁻¹) 0 0 = A 0 0 + B 0 1 * B 1 0 * (A 0 0 - A 1 1) ∧
    (B * A * B⁻¹) 0 1 = - B 0 0 * B 0 1 * (A 0 0 - A 1 1) ∧
    (B * A * B⁻¹) 1 0 = B 1 0 * B 1 1 * (A 0 0 - A 1 1) ∧
    (B * A * B⁻¹) 1 1 = A 1 1 - B 0 1 * B 1 0 * (A 0 0 - A 1 1) := by
  have hd := B.property
  rw [Matrix.det_fin_two] at hd
  change (B.val * A.val * Matrix.adjugate B.val) 0 0 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 0 1 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 1 0 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 1 1 = _
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hb, hc]
  constructor
  · nlinarith [congrArg (fun x : ℝ => x * A 0 0) hd]
  constructor
  · ring
  constructor
  · ring
  · nlinarith [congrArg (fun x : ℝ => x * A 1 1) hd]

/-- The off-diagonal product has a scalar quadratic recurrence. -/
theorem conjugate_diagonal_offdiag_product (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) :
    (B * A * B⁻¹) 0 1 * (B * A * B⁻¹) 1 0 =
      -(1 + B 0 1 * B 1 0) * (B 0 1 * B 1 0) * (A 0 0 - A 1 1)^2 := by
  have hd := B.property
  rw [Matrix.det_fin_two] at hd
  obtain ⟨_, he, hf, _⟩ := conjugate_diagonal_entries A B hb hc
  rw [he, hf]
  calc
    _ = -(B 0 0 * B 1 1) * (B 0 1 * B 1 0) * (A 0 0 - A 1 1)^2 := by ring
    _ = _ := by rw [show B 0 0 * B 1 1 = 1 + B 0 1 * B 1 0 by linarith]

/-- Backward diagonal propagation excludes the antidiagonal, trace-zero case. -/
theorem diagonal_of_conjugate_diagonal (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) (hdiff : A 0 0 ≠ A 1 1)
    (htrace : Matrix.trace B.val ≠ 0)
    (hnewb : (B * A * B⁻¹) 0 1 = 0) (hnewc : (B * A * B⁻¹) 1 0 = 0) :
    B 0 1 = 0 ∧ B 1 0 = 0 := by
  obtain ⟨_, he, hf, _⟩ := conjugate_diagonal_entries A B hb hc
  have hΔ : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hdiff
  rw [he] at hnewb
  rw [hf] at hnewc
  have hab : B 0 0 * B 0 1 = 0 := by
    have h := (mul_eq_zero.mp hnewb).resolve_right hΔ
    nlinarith
  have hcd : B 1 0 * B 1 1 = 0 := (mul_eq_zero.mp hnewc).resolve_right hΔ
  have hdet := B.property
  rw [Matrix.det_fin_two] at hdet
  by_cases hB : B 0 1 = 0
  · refine ⟨hB, ?_⟩
    have hd : B 1 1 ≠ 0 := by intro hd; rw [hB, hd] at hdet; norm_num at hdet
    exact (mul_eq_zero.mp hcd).resolve_right hd
  · have ha : B 0 0 = 0 := (mul_eq_zero.mp hab).resolve_right hB
    have hc' : B 1 0 ≠ 0 := by intro hc'; rw [ha, hc'] at hdet; norm_num at hdet
    have hd : B 1 1 = 0 := (mul_eq_zero.mp hcd).resolve_left hc'
    exfalso
    apply htrace
    simp [Matrix.trace_fin_two, ha, hd]

end WP.Geometry.HyperbolicMargulis
