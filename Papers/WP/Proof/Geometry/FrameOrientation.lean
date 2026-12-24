import Papers.WP.Proof.Geometry.FrameCollarAlgebra
import Papers.WP.Proof.Geometry.TwoEndpointStabilizer
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

theorem specialLinear_inv_neg (B : SL(2, ℝ)) : (-B)⁻¹ = -B⁻¹ :=
  inv_eq_iff_mul_eq_one.mpr (by rw [neg_mul_neg, mul_inv_cancel])

theorem signed_mem_inv (Γ : Subgroup SL(2, ℝ)) (B : SL(2, ℝ))
    (hB : B ∈ Γ ∨ -B ∈ Γ) : B⁻¹ ∈ Γ ∨ -B⁻¹ ∈ Γ := by
  rcases hB with hB | hB
  · exact Or.inl (Γ.inv_mem hB)
  · exact Or.inr (by simpa only [specialLinear_inv_neg] using Γ.inv_mem hB)

theorem signed_mem_mul_inv (Γ : Subgroup SL(2, ℝ)) (A B : SL(2, ℝ))
    (hA : A ∈ Γ ∨ -A ∈ Γ) (hB : B ∈ Γ ∨ -B ∈ Γ) :
    A * B⁻¹ ∈ Γ ∨ -(A * B⁻¹) ∈ Γ := by
  rcases hA with hA | hA <;> rcases signed_mem_inv Γ B hB with hB | hB
  · exact Or.inl (Γ.mul_mem hA hB)
  · exact Or.inr (by simpa only [mul_neg] using Γ.mul_mem hA hB)
  · exact Or.inr (by simpa only [neg_mul] using Γ.mul_mem hA hB)
  · exact Or.inl (by simpa only [neg_mul_neg] using Γ.mul_mem hA hB)

theorem abs_trace_ge_two_of_signed_mem (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (B : SL(2, ℝ)) (hB : B ∈ Γ ∨ -B ∈ Γ) : 2 ≤ |Matrix.trace B.val| := by
  rcases hB with hB | hB
  · exact HyperbolicModel.FreeLoops.abs_trace_ge_two Γ ⟨B, hB⟩
  · have h := HyperbolicModel.FreeLoops.abs_trace_ge_two Γ ⟨-B, hB⟩
    simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg] using h

theorem quarterTurn_axis (t : ℝ) : quarterTurn • axis t = axis (-t) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  apply Complex.ext
  all_goals
    norm_num [quarterTurn, axis, Real.exp_neg, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  all_goals field_simp [Real.exp_ne_zero]

theorem conjugateAxis_quarterTurn (P : SL(2, ℝ)) (t : ℝ) :
    conjugateAxis (P * quarterTurn) t = conjugateAxis P (-t) := by
  change (P * quarterTurn) • axis t = P • axis (-t)
  rw [mul_smul, quarterTurn_axis]

theorem range_conjugateAxis_quarterTurn (P : SL(2, ℝ)) :
    range (conjugateAxis (P * quarterTurn)) = range (conjugateAxis P) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, (conjugateAxis_quarterTurn P t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [conjugateAxis_quarterTurn, neg_neg]⟩

theorem quarterTurn_frameTranslation (P : SL(2, ℝ)) (b : ℝ) :
    (P * quarterTurn) * diagonal b * (P * quarterTurn)⁻¹ =
      (P * diagonal b * P⁻¹)⁻¹ := by
  calc
    _ = P * (quarterTurn * diagonal b * quarterTurn⁻¹) * P⁻¹ := by group
    _ = P * diagonal (-b) * P⁻¹ := by rw [quarterTurn_conjugate_diagonal]
    _ = (P * diagonal b * P⁻¹)⁻¹ := by rw [← diagonal_inv]; group

theorem disjoint_axis_inverse (B : SL(2, ℝ))
    (h : Disjoint (range axis) (range (conjugateAxis B))) :
    Disjoint (range axis) (range (conjugateAxis B⁻¹)) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he := congrArg (fun z : ℍ => B • z) (hs.trans ht.symm)
  change B • axis s = B • (B⁻¹ • axis t) at he
  rw [smul_inv_smul] at he
  exact Set.disjoint_left.mp h (mem_range_self t) ⟨s, he⟩

end WP.Geometry.HyperbolicCollar
