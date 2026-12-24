import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinDefect

/-! Insertion and dilaton equations on the mixed discrepancy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

theorem defect_one (g : ℕ) (d : List ℤ) (hs : Stable g d.length) :
    defect P g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * defect P g d := by
  rw [defect,defect,geometricPsi_dilaton g d hs,P.dilaton g d hs,mul_sub]

theorem mixed_step (g : ℕ) (d : List ℕ) (m : ℕ) :
    (m : ℝ) * mixedGap P g d m =
      ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        mixedGap P g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  simp_rw [mul_assoc, ← lower_hit P g d m,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold mixedGap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have h : ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * (l i : ℝ) = (m : ℝ) := by
    exact_mod_cast (mem_backgrounds_iff m l).mp hl
  simp_rw [← recover_hit P g d]
  rw [← h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mixed_dilaton (g : ℕ) (d : List ℕ) (m : ℕ) (hs : WP.Stable g d.length) :
    mixedGap P g (1 :: d) m =
      (2 * (g : ℝ) - 2 + d.length) * mixedGap P g d m +
      ∑ i : Fin m, insertionCoeff i.val * mixedGap P g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  simp_rw [← lower_hit P g d m]
  rw [Finset.sum_comm]
  unfold mixedGap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hv : WP.Stable g ((d ++ backgroundDegrees l).map Int.ofNat).length := by
    simp only [List.length_map, List.length_append, WP.Stable]
    unfold WP.Stable at hs
    omega
  simp_rw [← recover_hit P]
  change defect P g (1 :: (d ++ backgroundDegrees l).map Int.ofNat) * KMZ.mass l =
    _ + ∑ i, (l i : ℝ) * signed P g (d ++ backgroundDegrees l) * KMZ.mass l
  rw [defect_one P g _ hv, List.length_map, List.length_append,
    backgroundDegrees_length, Nat.cast_add, Nat.cast_sum, ← Finset.sum_mul, ← Finset.sum_mul]
  unfold signed
  ring

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
