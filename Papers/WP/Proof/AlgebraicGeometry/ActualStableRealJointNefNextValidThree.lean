import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreeProjection

/-! The genus-three case of the connected bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

private theorem three_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 8) :
    -(0.10) * Progression.W P 3 (i + v - 1) ≤ Progression.G P 3 i v ∧
    Progression.G P 3 i v ≤ upper 3 * Progression.W P 3 (i + v - 1) := by
  have hw := Progression.W_nonneg P (g := 3) (by decide) (k := i + v - 1) (by omega)
  rcases (show i = 2 ∧ v = 2 ∨ i = 2 ∧ v = 3 ∨ i = 2 ∧ v = 4 ∨ i = 2 ∧ v = 5 ∨
      i = 2 ∧ v = 6 ∨ i = 3 ∧ v = 3 ∨ i = 3 ∧ v = 4 ∨ i = 3 ∧ v = 5 ∨ i = 4 ∧ v = 4
      by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [upper,three_G_22] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_23] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_24] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_25] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_26] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_33] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_34] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_35] at hw ⊢
    constructor <;> linarith only [hw]
  · norm_num [upper,three_G_44] at hw ⊢
    constructor <;> linarith only [hw]

theorem three_valid : Valid P 3 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact three_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact three_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
