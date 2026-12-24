import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiLowGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopBoundary

/-! Unmarked auxiliary legs in the true cotangent integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


theorem string_auxiliary (g k : ℕ) (d : List ℤ) (hg : 1 ≤ g) (hd : 0 < d.length) :
    geometricPsi g (List.replicate (k+1) 0 ++ d) =
      ∑ j ∈ Finset.range d.length,
        geometricPsi g (List.replicate k 0 ++ d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable g L.length := by unfold WP.Stable; omega
  rw [List.replicate_succ, List.cons_append, geometricPsi_string g L hs, hn,
    Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, geometricPsi g (L.set j (L[j]! - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi := Finset.mem_range.mp hj
    have he : L[j]! = 0 := by
      apply List.getElem!_of_getElem?
      unfold L
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    apply geometricPsi_vanish
    exact Or.inr (.inl ⟨_, List.mem_set (show j < L.length by omega) _, by simp [he]⟩)
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : L[k+j]! = d[j]! := by
    simp [L, getElem!_def, List.getElem?_append_right]
  rw [he]
  simp [L, List.set_append_right]

theorem zeros_one (g k : ℕ) (hg : 1 ≤ g) (d : ℤ) :
    geometricPsi g (List.replicate k 0 ++ [d]) = geometricPsi g [d - k] := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [string_auxiliary _ _ _ hg (by simp)]
    simp only [List.length_singleton, Finset.sum_range_one, List.getElem!_cons_zero,
      List.set_cons_zero, ih]
    rw [Nat.cast_succ]
    ring_nf

theorem elliptic_one (k : ℕ) :
    geometricPsi 1 (List.replicate k 0 ++ [(k:ℤ)+1]) = 1 / 24 := by
  rw [zeros_one 1 k le_rfl, add_sub_cancel_left, geometricPsi_base_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
