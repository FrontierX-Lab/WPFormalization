import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZLowerings
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZInsertion

/-! Split the string sum into ordered original markings and background insertions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

theorem marked_lower (g : ℕ) (d : List ℤ)
    (hs : Stable g d.length) {N : ℕ} (l : Fin N → ℕ) :
    geometricPsi g (0::d ++ (backgroundDegrees l).map Int.ofNat) =
      (∑ j ∈ Finset.range d.length,
        geometricPsi g (d.set j (d[j]!-1) ++ (backgroundDegrees l).map Int.ofNat)) +
      ∑ i : Fin N, (l i:ℝ)*geometricPsi g (((i.val+1:ℕ):ℤ) :: d ++
        (backgroundDegrees (Function.update l i (l i-1))).map Int.ofNat) := by
  let e := d ++ (backgroundDegrees l).map Int.ofNat
  have hstable : Stable g e.length := by
    simp only [e,List.length_append,List.length_map]
    unfold Stable at *
    omega
  have he := geometricPsi_string g e hstable
  have hlen : e.length = d.length+(backgroundDegrees l).length := by simp [e]
  rw [hlen,Finset.sum_range_add] at he
  change geometricPsi g (0::e) = _
  rw [he,← lowerings g d l]
  apply congrArg₂ (fun x y : ℝ => x+y)
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hget : e[j]! = d[j]! := by
      apply List.getElem!_of_getElem?
      change (d ++ (backgroundDegrees l).map Int.ofNat)[j]? = some d[j]!
      rw [List.getElem?_append_left hj']
      simp [hj']
    rw [hget]
    congr 1
    simp [e,hj']
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hidx : d.length+j<e.length := by omega
    have hget : e[d.length+j]! = (((backgroundDegrees l)[j]!:ℕ):ℤ) := by
      apply List.getElem!_of_getElem?
      change (d ++ (backgroundDegrees l).map Int.ofNat)[d.length+j]? = _
      rw [List.getElem?_append_right (by omega)]
      simp [hj']
    have herase : e.eraseIdx (d.length+j) = d ++ ((backgroundDegrees l).eraseIdx j).map
        Int.ofNat := by
      change (d ++ (backgroundDegrees l).map Int.ofNat).eraseIdx (d.length+j) = _
      rw [List.eraseIdx_append_of_length_le (by omega)]
      simp only [Nat.add_sub_cancel_left,List.eraseIdx_map]
    rw [hget,geometricPsi_symmetry g _ _ (List.set_perm_cons_eraseIdx hidx _),herase]
    simp only [List.cons_append]

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
