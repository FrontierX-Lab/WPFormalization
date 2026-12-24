import Papers.WP.Proof.Geometry.ConjugatedSLGroup

noncomputable section
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

theorem quarterTurn_conjugate_diagonal (a : ℝ) :
    quarterTurn * diagonal a * quarterTurn⁻¹ = diagonal (-a) := by
  apply Subtype.ext
  change quarterTurn.val * (diagonal a).val * quarterTurn⁻¹.val = (diagonal (-a)).val
  rw [diagonal_val, diagonal_val, quarterTurn_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.exp_neg]

/-- The zero endpoint is treated by an actual quarter-turn conjugation of
the discrete subgroup, not by an assumed symmetric endpoint theorem. -/
theorem lower_entry_zero_of_signed_diagonal_mem (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (a : ℝ) (ha : a ≠ 0)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ)
    (B : SL(2, ℝ)) (hB : B ∈ Γ) (hb : B 0 1 = 0) : B 1 0 = 0 := by
  let H := conjugatedGroup Γ quarterTurn
  let := conjugatedGroup_discrete Γ quarterTurn
  have hA' : diagonal (-a) ∈ H ∨ -diagonal (-a) ∈ H := by
    rcases hA with hA | hA
    · left
      change quarterTurn * diagonal (-a) * quarterTurn⁻¹ ∈ Γ
      simpa only [quarterTurn_conjugate_diagonal, neg_neg] using hA
    · right
      change quarterTurn * (-diagonal (-a)) * quarterTurn⁻¹ ∈ Γ
      simpa only [mul_neg, neg_mul, quarterTurn_conjugate_diagonal, neg_neg] using hA
  let C := quarterTurn⁻¹ * B * quarterTurn
  have hC : C ∈ H := by
    change quarterTurn * C * quarterTurn⁻¹ ∈ Γ
    have he : quarterTurn * C * quarterTurn⁻¹ = B := by dsimp [C]; group
    rwa [he]
  have hC10 : C 1 0 = -B 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) (quarterTurn_conjugate_val B)
  have hC01 : C 0 1 = -B 1 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) (quarterTurn_conjugate_val B)
  have h := upper_entry_zero_of_signed_diagonal_mem H (-a) (neg_ne_zero.mpr ha)
    hA' C hC (by rw [hC10, hb, neg_zero])
  rw [hC01] at h
  exact neg_eq_zero.mp h

/-- In a discrete subgroup containing the actual signed diagonal, fixing
either ideal endpoint forces fixing both, also for signed second matrices. -/
theorem offDiagonal_zero_iff_of_signed_diagonal_mem (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (a : ℝ) (ha : a ≠ 0)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ)
    (B : SL(2, ℝ)) (hB : B ∈ Γ ∨ -B ∈ Γ) : B 0 1 = 0 ↔ B 1 0 = 0 := by
  constructor
  · intro hb
    rcases hB with hB | hB
    · exact lower_entry_zero_of_signed_diagonal_mem Γ a ha hA B hB hb
    · have h := lower_entry_zero_of_signed_diagonal_mem Γ a ha hA (-B) hB (by
        simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_zero] using congrArg Neg.neg hb)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero] using h
  · intro hc
    rcases hB with hB | hB
    · exact upper_entry_zero_of_signed_diagonal_mem Γ a ha hA B hB hc
    · have h := upper_entry_zero_of_signed_diagonal_mem Γ a ha hA (-B) hB (by
        simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_zero] using congrArg Neg.neg hc)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero] using h

end WP.Geometry.HyperbolicCollar
