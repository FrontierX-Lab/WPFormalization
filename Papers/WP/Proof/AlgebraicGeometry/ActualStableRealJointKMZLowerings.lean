import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZBackground
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiLowGenus

/-! Group the lowered background entries by degree on the actual signed pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

theorem lowerings (g : ℕ) (d : List ℤ) {m : ℕ} (l : Fin m → ℕ) :
    (∑ j ∈ Finset.range (backgroundDegrees l).length,
      geometricPsi g (((((backgroundDegrees l)[j]! : ℕ) : ℤ) - 1) :: d ++
        ((backgroundDegrees l).eraseIdx j).map Int.ofNat)) =
    ∑ i : Fin m, (l i : ℝ) * geometricPsi g (((i.val + 1 : ℕ) : ℤ) :: d ++
      (backgroundDegrees (Function.update l i (l i - 1))).map Int.ofNat) := by
  let G : ℕ → ℝ := fun k => if h : k - 2 < m then
    geometricPsi g (((k : ℤ) - 1) :: d ++
      (backgroundDegrees (Function.update l ⟨k - 2,h⟩ (l ⟨k - 2,h⟩ - 1))).map Int.ofNat) else 0
  have hG (i : Fin m) : G (i.val + 2) = geometricPsi g (((i.val + 1 : ℕ) : ℤ) :: d ++
      (backgroundDegrees (Function.update l i (l i - 1))).map Int.ofNat) := by
    simp [G,i.isLt]
    congr 2
    ring
  have hv := sum_map_background l G
  simp only [hG] at hv
  rw [← hv, ← sum_range_getElem]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  have hm : (backgroundDegrees l)[j]! ∈ backgroundDegrees l := by
    simp [h]
  obtain ⟨i,hi,he⟩ := (mem_backgroundDegrees l _).mp hm
  rw [he, hG i, show (((i.val + 2 : ℕ) : ℤ) - 1) = ((i.val + 1 : ℕ) : ℤ) by omega]
  apply geometricPsi_symmetry
  exact (List.Perm.refl (((i.val + 1 : ℕ) : ℤ) :: d)).append
    ((background_erase_perm l j h i he (Nat.pos_of_ne_zero hi)).map Int.ofNat)

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
