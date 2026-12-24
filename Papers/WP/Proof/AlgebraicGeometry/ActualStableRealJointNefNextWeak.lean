import Papers.WP.Proof.Statements.Coefficients

/-! Cancel the exact factorial and length scales in an interior bracket window. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem weakWindowWeight (P : PsiTheory) {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k)
    (ht : k < 3 * g - 2)
    (hw : (2 * (k : ℝ) + 1) * (((3 * g - 2 - k : ℕ) : ℝ) + 1) *
      bracketB P g (k - 1) * bracketB P g (k + 1) ≤
      (2 * (k : ℝ) + 3) * ((3 * g - 2 - k : ℕ) : ℝ) * bracketB P g k ^ 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let m := 3 * g - 2 - (j + 1 + 1)
  have h₁ : 3 * g - 2 - (j + 1) = m + 1 := by unfold m; omega
  have h₂ : 3 * g - 2 - j = m + 1 + 1 := by unfold m; omega
  have ho : 0 < (oddFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero j))
  rw [Nat.succ_eq_add_one j] at hw ⊢
  rw [Nat.add_sub_cancel, h₁] at hw
  rw [Nat.add_sub_cancel, mixedJ, mixedJ, mixedJ, h₁, h₂]
  change _ * (bracketB P g (j + 1 + 1) * (m.factorial : ℝ) /
    ((oddFactorial (j + 1 + 1) : ℝ) * 4 ^ (j + 1 + 1) * (2 * Real.pi ^ 2) ^ m)) ≤ _
  simp only [Nat.factorial_succ, oddFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, pow_succ] at hw ⊢
  field_simp
  convert hw using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
