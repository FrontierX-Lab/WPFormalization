import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVEdge

/-! The two endpoint values of the actual projected discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_G_zero (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) {v : ℕ} (hv : 1 ≤ v) :
    Progression.G P g 0 v = Progression.W P g (v - 1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  have he : pair P g (u + 1) 0 =
      (2 * (u : ℝ) + 3) * Progression.W P g u + 2 * drift P g u := by
    rw [pair]
    conv_lhs => unfold F
    simp only [Progression.W, F, drift, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show u + 1 + j = u + j + 1 by omega]
    have h := projected_zero_mark P hg (u + j)
    simp only [F] at h
    rw [← Finset.mul_sum, h, Nat.cast_add]
    ring
  rw [Progression.G, pair_symm, he]
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_succ, Nat.succ_sub_one]
  ring

theorem projected_G_one (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (v : ℕ) :
    Progression.G P g 1 v = 0 := by
  have he : pair P g v 1 = (2 * (v : ℝ) + 1) * Progression.W P g v + 2 * drift P g v := by
    rw [pair]
    simp only [Progression.W, F, drift, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := projected_one_mark P hg (v + j)
    simp only [F] at h
    rw [← Finset.mul_sum, h, Nat.cast_add]
    ring
  rw [Progression.G, pair_symm, he, show 1 + v - 1 = v by omega, Nat.cast_one]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
