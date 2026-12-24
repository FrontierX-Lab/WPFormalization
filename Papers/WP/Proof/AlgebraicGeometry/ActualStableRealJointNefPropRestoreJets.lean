import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRestore

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable (P : PsiTheory) {g i : ℕ}

theorem projectedB_from_Y (g i : ℕ) :
    projectedB P g i = Y P g 0 (i - 1) := by
  have he : rawJetB P g = fun k => normalized P g [0,k] 0 :=
    funext fun k => normalized_perm P _ (List.Perm.swap _ _ []) _
  rw [projectedB,he,Y]

theorem projectedC_from_G (hg : 2 ≤ g) (hi : 2 ≤ i) :
    projectedC P (g - 1) i = 4 * (W P g i + G P g (i - 1) 2) -
      F g (jetSeparating P g) (i - 1) := by
  rw [G,projected_two_pair P hg hi,show i - 1 + 2 - 1 = i by omega,
    Nat.cast_sub (by omega : 1 ≤ i)]
  push_cast
  ring

theorem projectedD_from_Y (g : ℕ) (hi : 2 ≤ i) :
    projectedD P g i = 24 * projectedB P g (i + 1) - 12 * Y P g 1 (i - 1) -
      12 * F g (jetProduct P g) (i - 1) := by
  simp only [projectedD,projectedB,Y,F,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [rawJetD_reduced,normalized_perm P _ (List.Perm.swap 1 (i - 1 + j) []) _,
    show i - 1 + j + 1 = i + 1 - 1 + j by omega]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
