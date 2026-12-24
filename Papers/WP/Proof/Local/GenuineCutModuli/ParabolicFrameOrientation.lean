import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.FrameOrientation

/-! Real determinant-one conjugacy preserves the direction of a signed
parabolic translation in every original normalized frame. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open scoped MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem unipotent_intertwiner_preserves_sign (A : SL(2, ℝ)) (s t : ℝ) (hs : s ≠ 0)
    (h : A * unipotent s = unipotent t * A) : 0 < s*t := by
  have h₁ := congrArg (fun g : SL(2, ℝ) => g 1 1) h
  change (A.val * (unipotent s).val) 1 1 = ((unipotent t).val * A.val) 1 1 at h₁
  simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two] at h₁
  have hC : A 1 0 = 0 := h₁.resolve_right hs
  have hD : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,hC,mul_zero,sub_zero] using A.det_coe
  have h₀ := congrArg (fun g : SL(2, ℝ) => g 0 1) h
  change (A.val * (unipotent s).val) 0 1 = ((unipotent t).val * A.val) 0 1 at h₀
  simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two] at h₀
  have he : A 0 0 * s = t * A 1 1 := by linarith
  have ht : t = A 0 0 * (A 0 0 * s) := by
    calc
      _ = (A 0 0 * A 1 1)*t := by rw [hD,one_mul]
      _ = A 0 0 * (t*A 1 1) := by ring
      _ = _ := by rw [←he]
  have hA : A 0 0 ≠ 0 := fun h => by simp [h] at hD
  calc
    0 < (A 0 0 * s) * (A 0 0 * s) := mul_self_pos.mpr (mul_ne_zero hA hs)
    _ = s*t := by rw [ht]; ring

private theorem no_negative_unipotent_intertwiner (A : SL(2, ℝ)) (s t : ℝ) :
    A * unipotent s ≠ -(unipotent t * A) := by
  intro h
  rw [← neg_mul] at h
  have h₀ := congrArg (fun g : SL(2, ℝ) => g 1 0) h
  change (A.val * (unipotent s).val) 1 0 = (-(unipotent t).val * A.val) 1 0 at h₀
  simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two] at h₀
  have hC : A 1 0 = 0 := by linarith
  have h₁ := congrArg (fun g : SL(2, ℝ) => g 1 1) h
  change (A.val * (unipotent s).val) 1 1 = (-(unipotent t).val * A.val) 1 1 at h₁
  simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two,hC] at h₁
  have hD : A 1 1 = 0 := by linarith
  have ht : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    exact (Matrix.det_fin_two A.val).symm.trans A.det_coe
  simp only [hC,hD,mul_zero,sub_zero] at ht
  exact zero_ne_one ht

/-- Positive versus negative translation is intrinsic to an actual real
conjugacy, even when the two trace signs are left as independent cases. -/
theorem signed_parabolic_frames_conjugate_same_sign (P Q g h d : SL(2, ℝ))
    (s t : ℝ) (hs : s ≠ 0)
    (hP : inFrame P g = unipotent s ∨ inFrame P g = -unipotent s)
    (hQ : inFrame Q h = unipotent t ∨ inFrame Q h = -unipotent t)
    (hConj : h = d*g*d⁻¹) : 0 < s*t := by
  let A := Q⁻¹*d*P
  have he : A * inFrame P g = inFrame Q h * A := by
    rw [hConj]
    dsimp [A,inFrame]
    group
  apply unipotent_intertwiner_preserves_sign A s t hs
  rcases hP with h₀ | h₀ <;> rcases hQ with h₁ | h₁ <;> rw [h₀,h₁] at he
  · exact he
  · exact (no_negative_unipotent_intertwiner A s t (by simpa only [neg_mul] using he)).elim
  · exact (no_negative_unipotent_intertwiner A s t (by
      rw [mul_neg] at he
      exact neg_eq_iff_eq_neg.mp he)).elim
  · simpa only [mul_neg,neg_mul,neg_inj] using he

/-- The signed width of the original inverse has the opposite sign in
exactly the same actual normalized parabolic frame. -/
theorem signed_parabolic_frame_inverse (P g : SL(2, ℝ)) (s : ℝ)
    (h : inFrame P g = unipotent s ∨ inFrame P g = -unipotent s) :
    inFrame P g⁻¹ = unipotent (-s) ∨ inFrame P g⁻¹ = -unipotent (-s) := by
  have he : inFrame P g⁻¹ = (inFrame P g)⁻¹ := by unfold inFrame; group
  have hU : (unipotent s)⁻¹ = unipotent (-s) := by
    apply Subtype.ext
    change Matrix.adjugate (unipotent s).val = (unipotent (-s)).val
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,unipotent]
  rw [he]
  rcases h with h | h
  · exact Or.inl (h ▸ hU)
  · rw [h,specialLinear_inv_neg,hU]
    exact Or.inr rfl

end WP.Geometry.HyperbolicCusps
