import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropChild

/-! Positivity of each projected descendant in the KdV formula. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_descendant (P : PsiTheory) {h g : ℕ} (d : List ℕ) (k : ℕ)
    (hc : 2 ≤ complexity h (d.length + 1))
    (hd : dimension h (d.length + 1) ≤ 3 * g)
    (hk : (k :: d).sum ≤ dimension h (d.length + 1)) :
    F g (fun i => normalized P h (i :: d) 0) k =
      normalizedChildren P h k (d.map Int.ofNat) 0 := by
  have ht := normalized_kernel_operator P h k d 0 hc hk ⟨le_rfl,y₀_pos.le⟩ 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, zero_add, add_zero] at ht
  rw [F_cut (l := deficit h (k :: d)) (by simp [deficit]; omega)]
  · exact ht
  intro j hj
  apply normalized_excess
  simp [deficit] at hj ⊢
  omega

theorem projected_descendant_nonneg (P : PsiTheory) {h g : ℕ} (d : List ℕ) (k : ℕ)
    (hc : 2 ≤ complexity h (d.length + 1))
    (hd : dimension h (d.length + 1) ≤ 3 * g) :
    0 ≤ F g (fun i => normalized P h (i :: d) 0) k := by
  by_cases hk : (k :: d).sum ≤ dimension h (d.length + 1)
  · rw [projected_descendant P d k hc hd hk]
    exact normalizedChildren_nonneg_step P h _ _ (by simpa using hc)
      (by intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact Int.natCast_nonneg i)
      0 ⟨le_rfl,y₀_pos.le⟩
  apply le_of_eq
  symm
  unfold F
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [normalized_excess P h ((k + j) :: d) 0 (by simp at hk ⊢; omega), mul_zero]

theorem projectedB_nonneg (P : PsiTheory) (g i : ℕ) : 0 ≤ projectedB P g i := by
  by_cases hg : g = 0
  · subst g
    simp [projectedB, rawJetB, F, normalized_unstable P 0 [i - 1,0] 0 (by simp [Stable])]
  exact projected_descendant_nonneg P (h := g) (g := g) [0] (i - 1)
    (by simp [complexity]; omega) (by simp [dimension])

theorem projectedC_nonneg (P : PsiTheory) (g i : ℕ) (hi : 2 ≤ i) :
    0 ≤ projectedC P g i := by
  by_cases hg : g = 0
  · rw [projectedC_excess P (by omega)]
  exact projected_descendant_nonneg P (h := g) (g := g) [0,0] (i - 1)
    (by simp [complexity]; omega) (by simp [dimension])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
