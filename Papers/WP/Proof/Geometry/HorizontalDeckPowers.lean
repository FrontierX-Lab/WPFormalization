import Papers.WP.Proof.Geometry.UnipotentCentralizer

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

theorem pow_horizontal_action (A : SL(2, ℝ)) (q : ℝ)
    (hA : ∀ z : ℍ, A • z = q +ᵥ z) (n : ℕ) (z : ℍ) :
    A ^ n • z = ((n : ℝ) * q) +ᵥ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, hA, ih, ← add_vadd]
    congr 1
    push_cast
    ring

theorem inv_horizontal_action (A : SL(2, ℝ)) (q : ℝ)
    (hA : ∀ z : ℍ, A • z = q +ᵥ z) (z : ℍ) : A⁻¹ • z = (-q) +ᵥ z := by
  apply (isometry_smul ℍ A).injective
  dsimp only
  rw [smul_inv_smul, hA, ← add_vadd]
  simp

theorem zpow_horizontal_action (A : SL(2, ℝ)) (q : ℝ)
    (hA : ∀ z : ℍ, A • z = q +ᵥ z) (n : ℤ) (z : ℍ) :
    A ^ n • z = ((n : ℝ) * q) +ᵥ z := by
  cases n with
  | ofNat n => simpa using pow_horizontal_action A q hA n z
  | negSucc n =>
    have h := pow_horizontal_action A⁻¹ (-q) (inv_horizontal_action A q hA) (n + 1) z
    simpa only [zpow_negSucc, inv_pow, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
      neg_mul, mul_neg] using h

theorem horizontal_shift_unique (A : SL(2, ℝ)) (q r : ℝ)
    (hq : ∀ z : ℍ, A • z = q +ᵥ z) (hr : ∀ z : ℍ, A • z = r +ᵥ z) : q = r :=
  UpperHalfPlane.vadd_left_injective UpperHalfPlane.I ((hq _).symm.trans (hr _))

theorem horizontal_deck_unique (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a b : Γ) (q : ℝ)
    (ha : ∀ z : ℍ, (a : SL(2, ℝ)) • z = q +ᵥ z)
    (hb : ∀ z : ℍ, (b : SL(2, ℝ)) • z = q +ᵥ z) : a = b := by
  apply IsCancelSMul.right_cancel _ _ UpperHalfPlane.I
  exact (ha _).trans (hb _).symm

theorem signed_unipotent_abs_trace (A : SL(2, ℝ)) (q : ℝ)
    (hA : A = unipotent q ∨ A = -unipotent q) : |Matrix.trace A.val| = 2 := by
  rcases hA with rfl | rfl
  · norm_num [Matrix.trace, Fin.sum_univ_two, unipotent]
  · change |Matrix.trace (-(unipotent q).val)| = 2
    norm_num [Matrix.trace, Fin.sum_univ_two, unipotent]

/-- The least genuine positive deck translation is primitive in the entire
original group, not only among previously chosen horizontal elements. -/
theorem primitive_of_least_horizontal_shift (Γ : Subgroup SL(2, ℝ))
    (δ : Γ) (q : ℝ) (hq : IsLeast {s : ℝ | s ∈ horizontalShifts Γ ∧ 0 < s} q)
    (hδ : (δ : SL(2, ℝ)) = unipotent q ∨ (δ : SL(2, ℝ)) = -unipotent q) :
    ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ := by
  intro η m hm hroot
  have hc : Commute δ η := by
    rw [← hroot]
    exact (Commute.self_pow η m).symm
  obtain ⟨s,hs⟩ := signed_unipotent_of_commute_signed δ η q hq.1.2.ne' hδ
    (hc.map Γ.subtype)
  have hη := signed_unipotent_action η s hs
  have he := congrArg (fun g : Γ => (g : SL(2, ℝ)) • UpperHalfPlane.I) hroot
  change (η : SL(2, ℝ)) ^ m • UpperHalfPlane.I = (δ : SL(2, ℝ)) • UpperHalfPlane.I at he
  rw [pow_horizontal_action _ _ hη, signed_unipotent_action _ _ hδ] at he
  have hms := UpperHalfPlane.vadd_left_injective UpperHalfPlane.I he
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hspos : 0 < s := by nlinarith only [hms,hmreal,hq.1.2]
  have hqs : q ≤ s := hq.2 ⟨⟨η,hη⟩,hspos⟩
  nlinarith only [hms,hq.1.2,hqs,mul_le_mul_of_nonneg_right hmreal hspos.le]

end WP.Geometry.HyperbolicCusps
