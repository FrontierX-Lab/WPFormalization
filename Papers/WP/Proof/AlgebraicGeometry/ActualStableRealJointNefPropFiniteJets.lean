import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRestoreJets

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable (P : PsiTheory) {g i : ℕ}

theorem F_rawJetB {h : ℕ} (hh : h ≤ g) (i : ℕ) :
    F g (rawJetB P h) (i - 1) = projectedB P h i :=
  jetF_reduce hh (fun k hk => rawJetB_excess P h k (by omega)) _

theorem D_of_projected (g : ℕ) (hi : 2 ≤ i) :
    projectedD P g i = 24 * projectedB P g (i + 1) - 12 * Y P g 1 (i - 1) -
      12 * ∑ j ∈ Finset.range (g + 1), rawJetB P j 0 * projectedB P (g - j) i := by
  rw [projectedD_from_Y P g hi]
  congr 2
  simp only [F,jetProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← F_rawJetB P (Nat.sub_le g j) i,F,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ _ _)

theorem C_of_projected (hg : 2 ≤ g) (hi : 2 ≤ i) :
    projectedC P (g - 1) i = 4 * (W P g i + G P g (i - 1) 2) -
      ∑ j ∈ Finset.range (g + 1),
        (q P j 0 * projectedB P (g - j) i + projectedB P j i * q P (g - j) 0) := by
  rw [projectedC_from_G P hg hi]
  congr 1
  simp only [F,jetSeparating,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← F_rawJetB P (Nat.sub_le g j) i, ← F_rawJetB P hj' i]
  simp only [F,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
