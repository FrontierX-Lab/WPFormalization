import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZInsertion

/-! The dilaton equation after summing over all geometric background insertions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

theorem backgroundSum_dilaton (g : ℕ) (d : List ℕ) (m : ℕ) (hs : WP.Stable g d.length) :
    backgroundSum g (1 :: d) m =
      (2 * (g : ℝ) - 2 + d.length) * backgroundSum g d m +
      ∑ i : Fin m, insertionCoeff i.val * backgroundSum g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  simp_rw [← lower_insertion g d m]
  rw [Finset.sum_comm]
  unfold backgroundSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hv : WP.Stable g ((d ++ backgroundDegrees l).map Int.ofNat).length := by
    simp only [List.length_map, List.length_append, WP.Stable]
    unfold WP.Stable at hs
    omega
  simp_rw [← insertion_recover]
  change geometricPsi g (1 :: (d ++ backgroundDegrees l).map Int.ofNat) * mass l =
    _ + ∑ i, (l i : ℝ) * pureValue g (d ++ backgroundDegrees l) * mass l
  rw [geometricPsi_dilaton g _ hv, List.length_map, List.length_append,
    backgroundDegrees_length, Nat.cast_add, Nat.cast_sum, ← Finset.sum_mul, ← Finset.sum_mul]
  unfold pureValue mass
  ring

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
