import Papers.WP.Proof.Geometry.ActualActiveVerticalIntervals

/-! Translations of the actual return words give the marked period of
active descending intervals on the normalized unit cusp. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set MeasureTheory HyperbolicCusps HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

def returnPole (A : SL(2, ℝ)) : ℝ := A 0 0 / A 1 0

variable (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

abbrev ActiveReturns := {a : Γ // activeWord Γ a}

def shiftReturn (n : ℤ) : Γ ≃ Γ := (MulAut.conj (γ ^ n)).toEquiv

private theorem signed_unipotent_conj_entries (A U : SL(2, ℝ)) (t s : ℝ)
    (hs : s = 1 ∨ s = -1) (h00 : U 0 0 = s) (h01 : U 0 1 = s * t)
    (h10 : U 1 0 = 0) (h11 : U 1 1 = s) :
    (U * A * U⁻¹) 0 0 = A 0 0 + t * A 1 0 ∧
      (U * A * U⁻¹) 1 0 = A 1 0 ∧ diagonalSum (U * A * U⁻¹) = diagonalSum A := by
  unfold diagonalSum
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [h00, h01, h10, h11] <;> ring

include hu in
theorem shift_matrix (a : Γ) (n : ℤ) :
    let A : SL(2, ℝ) := a
    let B : SL(2, ℝ) := shiftReturn Γ γ n a
    B 0 0 = A 0 0 + (n : ℝ) * A 1 0 ∧ B 1 0 = A 1 0 ∧ diagonalSum B = diagonalSum A := by
  have he := signed_inFrame_zpow_in_cusp_frame 1 γ 1 one_ne_zero hu n
  simp only [inFrame, inv_one, one_mul, mul_one] at he
  let G := (γ : SL(2, ℝ)) ^ n
  have hg : (shiftReturn Γ γ n a : SL(2, ℝ)) = G * (a : SL(2, ℝ)) * G⁻¹ := by
    change ((γ ^ n * a * (γ ^ n)⁻¹ : Γ) : SL(2, ℝ)) = _
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
  dsimp only
  rw [hg]
  unfold G
  rcases he with he | he
  · rw [he]
    apply signed_unipotent_conj_entries _ _ (n : ℝ) 1 (Or.inl rfl)
    · rfl
    · exact (one_mul (n : ℝ)).symm
    · rfl
    · rfl
  · rw [he]
    have hNeg (i j : Fin 2) :
        (-unipotent (n : ℝ)) i j = -(unipotent (n : ℝ) i j) := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    apply signed_unipotent_conj_entries _ _ (n : ℝ) (-1) (Or.inr rfl)
    · exact hNeg 0 0
    · have hU : unipotent (n : ℝ) 0 1 = (n : ℝ) := rfl
      calc
        (-unipotent (n : ℝ)) 0 1 = -(unipotent (n : ℝ) 0 1) := hNeg 0 1
        _ = -(n : ℝ) := congrArg Neg.neg hU
        _ = (-1) * (n : ℝ) := (neg_one_mul (n : ℝ)).symm
    · exact (hNeg 1 0).trans (show -(0 : ℝ) = 0 from neg_zero)
    · exact hNeg 1 1

include hu in
theorem lowerHeight_shift (a : Γ) (n : ℤ) (x : ℝ) :
    lowerHeight (shiftReturn Γ γ n a) (x + n) = lowerHeight a x := by
  obtain ⟨h₀, h₁, h₂⟩ := shift_matrix Γ γ hu a n
  have he : signedOffset (shiftReturn Γ γ n a) (x + n) = signedOffset a x := by
    rw [signedOffset, signedOffset, h₀, h₁, h₂]
    split <;> ring
  simp only [lowerHeight, clippedOffset, smallerMultiplier, he, h₁, h₂]

theorem activeWord_lower_left (a : ActiveReturns Γ) : (a.val : SL(2, ℝ)) 1 0 ≠ 0 := by
  intro h
  obtain ⟨x, hx, _⟩ := a.property
  simp [lowerHeight, h] at hx

include hu in
theorem returnPole_shift (a : ActiveReturns Γ) (n : ℤ) :
    returnPole (shiftReturn Γ γ n a.val) = returnPole a.val + n := by
  obtain ⟨h₀, h₁, _⟩ := shift_matrix Γ γ hu a.val n
  rw [returnPole, returnPole, h₀, h₁, add_div, mul_div_cancel_right₀ _ (activeWord_lower_left Γ a)]

include hu in
theorem activeWord_shift (a : Γ) (n : ℤ) :
    activeWord Γ a ↔ activeWord Γ (shiftReturn Γ γ n a) := by
  constructor
  · rintro ⟨x, hx, hm⟩
    refine ⟨x + n, ?_, ?_⟩
    · rwa [lowerHeight_shift Γ γ hu]
    · intro b
      obtain ⟨c, rfl⟩ := (shiftReturn Γ γ n).surjective b
      rw [lowerHeight_shift Γ γ hu, lowerHeight_shift Γ γ hu]
      exact hm c
  · rintro ⟨x, hx, hm⟩
    have he (c : Γ) : lowerHeight (shiftReturn Γ γ n c) x = lowerHeight c (x - n) := by
      simpa only [sub_add_cancel] using lowerHeight_shift Γ γ hu c n (x - n)
    refine ⟨x - n, (he a) ▸ hx, ?_⟩
    intro c
    rw [← he, ← he]
    exact hm _

def shiftActiveReturn (n : ℤ) (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1) :
    Equiv.Perm (ActiveReturns Γ) :=
  (shiftReturn Γ γ n).subtypeEquiv fun a => activeWord_shift Γ γ hu a n

end WP.Geometry.HyperbolicGaps
