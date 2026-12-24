import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZBackground
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiLowGenus

/-! Remove one specified insertion from the geometric background sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

def mass {m : ℕ} (l : Fin m → ℕ) : ℝ :=
  ∏ j, insertionCoeff j.val ^ l j / (l j).factorial

theorem lower_insertion (g : ℕ) (d : List ℕ) (m : ℕ) (i : Fin m) (t : ℕ) :
    (∑ l ∈ backgrounds m, (l i : ℝ) * pureValue g
      ((t :: d) ++ backgroundDegrees (Function.update l i (l i - 1))) * mass l) =
      insertionCoeff i.val * backgroundSum g (t :: d) (m - (i.val + 1)) := by
  let f : Fin m → ℝ := fun j => insertionCoeff j.val
  let a : (Fin m → ℕ) → ℝ := fun l => pureValue g ((t :: d) ++ backgroundDegrees l)
  have hi : i.val + 1 ≤ m := i.isLt
  have hs := sum_background_raise i
    (show m - (i.val + 1) + (i.val + 1) ≤ m by omega) f a
  rw [Nat.sub_add_cancel hi, backgroundVectors_diagonal] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    exact mul_right_comm _ _ _
  apply congrArg (insertionCoeff i.val * ·)
  suffices ∀ k ≤ m, (∑ l ∈ backgroundVectors m m k, mass l * a l) =
      backgroundSum g (t :: d) k from this _ (Nat.sub_le _ _)
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  dsimp only [a, mass]
  rw [sum_backgroundVectors_zeroExtend k s (k + s) hk]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend, background_weight_zeroExtend]
  exact mul_comm _ _

theorem insertion_recover (g : ℕ) (d : List ℕ) {m : ℕ} (i : Fin m) (l : Fin m → ℕ) :
    (l i : ℝ) * pureValue g (d ++ backgroundDegrees l) =
      (l i : ℝ) * pureValue g (((i.val + 2) :: d) ++
        backgroundDegrees (Function.update l i (l i - 1))) := by
  by_cases hi : 0 < l i
  · have hp := ((background_cons_update_perm l i hi).symm.append_left d).trans List.perm_middle
    exact congrArg ((l i : ℝ) * ·) (geometricPsi_symmetry g _ _ (hp.map _))
  have hz : l i = 0 := by omega
  simp [hz]

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
