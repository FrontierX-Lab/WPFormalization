import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVDbound

/-! Virasoro endpoints of the projected second mark. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_zero_mark (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (i : ℕ) :
    F g (fun v => normalized P g [i + 1,v] 0) 0 =
      (2 * (i : ℝ) + 3) * q P g i := by
  have he : (fun v => normalized P g [i + 1,v] 0) =
      fun v => normalized P g [v,i + 1] 0 :=
    funext fun v => normalized_perm P g (List.Perm.swap v (i + 1) []) 0
  rw [he]
  by_cases hi : i + 2 ≤ 3 * g
  · rw [projected_descendant P (h := g) (g := g) [i + 1] 0
      (by simp [complexity]; omega) (by simp [dimension]) (by simp [dimension]; omega)]
    norm_num [normalizedChildren_as_normInt, normInt, q]
    left
    ring
  unfold F q
  rw [normalized_excess P g [i] 0 (by simp [dimension]; omega), mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [normalized_excess P g _ 0 (by simp [dimension]; omega), mul_zero]

theorem projected_one_mark (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (i : ℕ) :
    F g (fun v => normalized P g [i,v] 0) 1 =
      (2 * (i : ℝ) + 1) * q P g i := by
  have he : (fun v => normalized P g [i,v] 0) = fun v => normalized P g [v,i] 0 :=
    funext fun v => normalized_perm P g (List.Perm.swap v i []) 0
  rw [he]
  by_cases hi : i + 2 ≤ 3 * g
  · rw [projected_descendant P (h := g) (g := g) [i] 1
      (by simp [complexity]; omega) (by simp [dimension]) (by simp [dimension]; omega)]
    norm_num [normalizedChildren_as_normInt, normInt, q]
  unfold F q
  rw [normalized_excess P g [i] 0 (by simp [dimension]; omega), mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [normalized_excess P g _ 0 (by simp [dimension]; omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
