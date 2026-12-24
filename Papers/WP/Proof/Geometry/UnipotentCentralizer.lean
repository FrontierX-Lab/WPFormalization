import Papers.WP.Proof.Geometry.HorizontalDeckShifts

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

/-- The literal real SL₂ centralizer of a nonidentity horizontal unipotent.
The central sign is retained; no membership of `-I` in a deck group is assumed. -/
theorem signed_unipotent_of_commute (s : ℝ) (hs : s ≠ 0) (B : SL(2, ℝ))
    (h : Commute (unipotent s) B) :
    ∃ t : ℝ, B = unipotent t ∨ B = -unipotent t := by
  have h00 := congrArg (fun A : SL(2, ℝ) => A 0 0) h.eq
  have h01 := congrArg (fun A : SL(2, ℝ) => A 0 1) h.eq
  change ((unipotent s).val * B.val) 0 0 = (B.val * (unipotent s).val) 0 0 at h00
  change ((unipotent s).val * B.val) 0 1 = (B.val * (unipotent s).val) 0 1 at h01
  norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have hc : B 1 0 = 0 := h00.resolve_left hs
  have hd : B 0 0 = B 1 1 := by
    have he : s * (B 0 0 - B 1 1) = 0 := by nlinarith [h01]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using B.det_coe
  rw [← hd, hc, mul_zero, sub_zero] at hdet
  have hone : (B 0 0 - 1) * (B 0 0 + 1) = 0 := by nlinarith [hdet]
  rcases mul_eq_zero.mp hone with hpos | hneg
  · have ha : B 0 0 = 1 := by linarith
    refine ⟨B 0 1,Or.inl ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent, hc, ← hd, ha]
  · have ha : B 0 0 = -1 := by linarith
    refine ⟨-B 0 1,Or.inr ?_⟩
    apply Subtype.ext
    change B.val = -(unipotent (-B 0 1)).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent, hc, ← hd, ha]

/-- The same centralizer calculation for either actual SL representative
of a parabolic translation. -/
theorem signed_unipotent_of_commute_signed (A B : SL(2, ℝ)) (s : ℝ) (hs : s ≠ 0)
    (hA : A = unipotent s ∨ A = -unipotent s) (hcomm : Commute A B) :
    ∃ t : ℝ, B = unipotent t ∨ B = -unipotent t := by
  apply signed_unipotent_of_commute s hs B
  rcases hA with hA | hA
  · rwa [hA] at hcomm
  · rw [hA] at hcomm
    simpa only [neg_neg] using hcomm.neg_left

/-- Both central signs induce the same actual horizontal translation. -/
theorem signed_unipotent_action (A : SL(2, ℝ)) (q : ℝ)
    (hA : A = unipotent q ∨ A = -unipotent q) (z : ℍ) : A • z = q +ᵥ z := by
  rcases hA with rfl | rfl
  · exact unipotent_smul q z
  · rw [HyperbolicModel.Axial.neg_smul, unipotent_smul]

/-- Actual deck elements acting by horizontal translations commute,
using freeness of the original action rather than quotienting away a sign. -/
theorem commute_of_horizontal_actions (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a b : Γ) (q r : ℝ)
    (ha : ∀ z : ℍ, (a : SL(2, ℝ)) • z = q +ᵥ z)
    (hb : ∀ z : ℍ, (b : SL(2, ℝ)) • z = r +ᵥ z) : Commute a b := by
  change a * b = b * a
  apply IsCancelSMul.right_cancel _ _ UpperHalfPlane.I
  change ((a : SL(2, ℝ)) * (b : SL(2, ℝ))) • UpperHalfPlane.I =
    ((b : SL(2, ℝ)) * (a : SL(2, ℝ))) • UpperHalfPlane.I
  rw [mul_smul, mul_smul, hb, ha, ha, hb, ← add_vadd, ← add_vadd, add_comm q r]

end WP.Geometry.HyperbolicCusps
