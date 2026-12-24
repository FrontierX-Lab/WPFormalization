import Papers.WP.Proof.Geometry.FrameCollarAlgebra
import Papers.WP.Proof.Geometry.TwoEndpointStabilizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

theorem axis_intersection_of_conjugate_offDiagonal_zero (P : SL(2, ℝ))
    (b : ℝ) (hb : b ≠ 0)
    (h₀₁ : (P * diagonal b * P⁻¹) 0 1 = 0)
    (h₁₀ : (P * diagonal b * P⁻¹) 1 0 = 0) :
    (range axis ∩ range (conjugateAxis P)).Nonempty := by
  have hs : Real.sinh (b / 2) ≠ 0 := by
    intro h
    have hzero : b / 2 = 0 := Real.sinh_eq_zero.mp h
    exact hb (by linarith)
  have hv := frameTranslation_val P b
  have he₀₁ : (P * diagonal b * P⁻¹) 0 1 =
      -2 * P 0 0 * P 0 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hv
  have he₁₀ : (P * diagonal b * P⁻¹) 1 0 =
      2 * P 1 0 * P 1 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hv
  rw [he₀₁] at h₀₁
  rw [he₁₀] at h₁₀
  have hab : P 0 0 * P 0 1 = 0 :=
    (mul_eq_zero.mp (show (P 0 0 * P 0 1) * Real.sinh (b / 2) = 0 by
      nlinarith only [h₀₁])).resolve_right hs
  have hcd : P 1 0 * P 1 1 = 0 :=
    (mul_eq_zero.mp (show (P 1 0 * P 1 1) * Real.sinh (b / 2) = 0 by
      nlinarith only [h₁₀])).resolve_right hs
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using P.property
  have hr : (conjugateAxis P 0).re = 0 := by
    rcases mul_eq_zero.mp hab with ha | hb
    all_goals rcases mul_eq_zero.mp hcd with hc | hd
    all_goals simp_all [conjugateAxis, smul_axis_re]
  exact ⟨conjugateAxis P 0, (mem_range_axis_iff _).mpr hr, mem_range_self 0⟩

/-- Two distinct disjoint actual hyperbolic axes of a discrete group cannot
share either ideal endpoint. The invariant has strictly larger absolute
value than one; both endpoint and both central-sign cases are included. -/
theorem frameSeparation_abs_gt_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ) (P : SL(2, ℝ))
    (hB : P * diagonal b * P⁻¹ ∈ Γ ∨ -(P * diagonal b * P⁻¹) ∈ Γ)
    (hd : Disjoint (range axis) (range (conjugateAxis P))) :
    1 < |frameSeparation P| := by
  have hn := coefficient_product_nonneg_of_disjoint_axes P hd
  have hs := frameSeparation_sq P
  by_contra h
  have hle : |frameSeparation P| ≤ 1 := le_of_not_gt h
  have hprod : (P 0 0 * P 1 0) * (P 0 1 * P 1 1) = 0 := by
    have hsle : frameSeparation P ^ 2 ≤ 1 := by
      nlinarith only [hle, abs_nonneg (frameSeparation P), sq_abs (frameSeparation P)]
    nlinarith only [hn, hs, hsle]
  let B := P * diagonal b * P⁻¹
  have hv := frameTranslation_val P b
  have he₀₁ : B 0 1 = -2 * P 0 0 * P 0 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hv
  have he₁₀ : B 1 0 = 2 * P 1 0 * P 1 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hv
  have heprod : B 0 1 * B 1 0 = 0 := by
    rw [he₀₁, he₁₀]
    calc
      _ = -4 * ((P 0 0 * P 1 0) * (P 0 1 * P 1 1)) * Real.sinh (b / 2) ^ 2 := by ring
      _ = 0 := by rw [hprod]; ring
  have hi := offDiagonal_zero_iff_of_signed_diagonal_mem Γ a ha hA B hB
  have hboth : B 0 1 = 0 ∧ B 1 0 = 0 := by
    rcases mul_eq_zero.mp heprod with h | h
    · exact ⟨h, hi.mp h⟩
    · exact ⟨hi.mpr h, h⟩
  exact (axis_intersection_of_conjugate_offDiagonal_zero P b hb hboth.1 hboth.2).ne_empty
    (Set.disjoint_iff_inter_eq_empty.mp hd)

end WP.Geometry.HyperbolicCollar
