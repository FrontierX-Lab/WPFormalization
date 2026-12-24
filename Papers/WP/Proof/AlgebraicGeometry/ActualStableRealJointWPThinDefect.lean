import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZString
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZDilaton
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroSeed

/-! Measure the discrepancy of the mixed coefficients before descendant comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

def defect (g : ℕ) (d : List ℤ) := geometricPsi g d - P.psi g d

abbrev signed (g : ℕ) (d : List ℕ) := defect P g (d.map Int.ofNat)

def mixedGap (g : ℕ) (d : List ℕ) (m : ℕ) : ℝ :=
  ∑ l ∈ backgrounds m, signed P g (d ++ backgroundDegrees l) * KMZ.mass l

theorem defect_perm (g : ℕ) (d e : List ℤ) (h : d.Perm e) :
    defect P g d = defect P g e := by
  rw [defect,defect,geometricPsi_symmetry g _ _ h,P.symmetry g _ _ h]

theorem mixed_perm (g : ℕ) {d e : List ℕ} (h : d.Perm e) (m : ℕ) :
    mixedGap P g d m = mixedGap P g e m :=
  Finset.sum_congr rfl fun _ _ => congrArg (· * _)
    (defect_perm P g _ _ ((h.append_right _).map _))

theorem mixed_iff (g : ℕ) (d : List ℕ) :
    mixedGap P g d (deficit g d) = 0 ↔ geometricKappaSum g d = External.kappaPsiSum P g d := by
  rw [← sub_eq_zero (a := geometricKappaSum g d), geometricKappaSum,External.kappaPsiSum,
    ← Finset.sum_sub_distrib]
  simp only [mixedGap,signed,defect,sub_mul]
  rfl

theorem lower_hit (g : ℕ) (d : List ℕ) (m : ℕ) (i : Fin m) (t : ℕ) :
    (∑ l ∈ backgrounds m, (l i : ℝ) * signed P g
      ((t :: d) ++ backgroundDegrees (Function.update l i (l i - 1))) * KMZ.mass l) =
      insertionCoeff i.val * mixedGap P g (t :: d) (m - (i.val + 1)) := by
  let f : Fin m → ℝ := fun j => insertionCoeff j.val
  let a : (Fin m → ℕ) → ℝ := fun l => signed P g ((t :: d) ++ backgroundDegrees l)
  have hi : i.val + 1 ≤ m := i.isLt
  have hs := sum_background_raise i
    (show m - (i.val + 1) + (i.val + 1) ≤ m by omega) f a
  rw [Nat.sub_add_cancel hi, backgroundVectors_diagonal] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    exact mul_right_comm _ _ _
  apply congrArg (insertionCoeff i.val * ·)
  suffices ∀ k ≤ m, (∑ l ∈ backgroundVectors m m k, KMZ.mass l * a l) =
      mixedGap P g (t :: d) k from this _ (Nat.sub_le _ _)
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  dsimp only [a, KMZ.mass]
  rw [sum_backgroundVectors_zeroExtend k s (k + s) hk]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend, background_weight_zeroExtend]
  exact mul_comm _ _

theorem recover_hit (g : ℕ) (d : List ℕ) {m : ℕ} (i : Fin m) (l : Fin m → ℕ) :
    (l i : ℝ) * signed P g (d ++ backgroundDegrees l) =
      (l i : ℝ) * signed P g (((i.val + 2) :: d) ++
        backgroundDegrees (Function.update l i (l i - 1))) := by
  by_cases hi : 0 < l i
  · have hp := ((background_cons_update_perm l i hi).symm.append_left d).trans List.perm_middle
    exact congrArg ((l i : ℝ) * ·) (defect_perm P g _ _ (hp.map _))
  have hz : l i = 0 := by omega
  simp [hz]

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
