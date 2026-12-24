import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVRecover

/-! Bounds on the projected first derivative from the connected discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem jetB_compare (P : PsiTheory) (g i j : ℕ) :
    F g (fun v => (2 * ((i : ℝ) + v) - 1) * q P g (i - 2 + v)) j =
      (2 * ((i : ℝ) + j) - 1) * Progression.W P g (i - 2 + j) +
        2 * drift P g (i - 2 + j) := by
  simp only [Progression.W, F, drift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [Nat.cast_add, Nat.add_assoc (i - 2) j u]
  ring

theorem projectedB_bound (P : PsiTheory) {g i : ℕ} (hi : 2 ≤ i) (ht : i ≤ 3 * g)
    (hG : ∀ j, i + j ≤ 3 * g →
      Progression.G P g j (i - 1) ≤ Progression.W P g (i - 2 + j)) :
    projectedB P g i ≤ (2 * (i : ℝ) - 1) * q P g (i - 2) := by
  let f := fun v => F g (fun n => normalized P g [v,n] 0) (i - 1)
  let t := fun v => (2 * ((i : ℝ) + v) - 1) * q P g (i - 2 + v)
  have hf (j) (hj : 3 * g - i < j) : f j = 0 := by
    unfold f F
    apply Finset.sum_eq_zero
    intro r _
    dsimp only
    rw [normalized_excess P g _ 0 (by simp [dimension]; omega), mul_zero]
  have hh (j) (hj : 3 * g - i < j) : t j = 0 := by
    unfold t
    rw [q_high P (by omega), mul_zero]
  have he (j) (hj : j ≤ 3 * g - i) : F g f j ≤ F g t j := by
    change pair P g j (i - 1) ≤ _
    unfold t
    rw [jetB_compare]
    have h := hG j (by omega)
    unfold Progression.G at h
    rw [show j + (i - 1) - 1 = i - 2 + j by omega,
      Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at h
    linarith only [h]
  have h := jetF_order (n := 3 * g - i) (g := g) (by omega) hf hh he
  have hp : (fun n => normalized P g [0,n] 0) = rawJetB P g :=
    funext fun n => normalized_perm P _ (List.Perm.swap n 0 []) _
  simpa only [f,t,hp,Nat.cast_zero,add_zero,Nat.add_zero,projectedB] using h

theorem projectedB_two (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) :
    projectedB P g 2 = q P g 0 := by
  have hp : (fun n => normalized P g [0,n] 0) = rawJetB P g :=
    funext fun n => normalized_perm P _ (List.Perm.swap n 0 []) _
  have h := projected_one_mark P hg 0
  rw [hp, Nat.cast_zero, mul_zero, zero_add, one_mul] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
