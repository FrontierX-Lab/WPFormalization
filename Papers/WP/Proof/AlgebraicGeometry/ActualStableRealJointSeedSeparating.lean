import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedLoop

/-! Every separating elliptic pair in the three primitive genus-two strata. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


open Finset

theorem elliptic_split (L : List ℤ) (hL : ∀ a ∈ L, 0 ≤ a) (I : Finset ℕ) :
    Separating.value 2 L 1 I =
      geometricPsi 1 (0 :: 0 :: WP.selected L I) *
      geometricPsi 1 (0 :: 0 :: WP.selected L (range L.length \ I)) := by
  rw [Separating.value, dite_eq_left (by decide : 0 < 1 ∧ 1 < (2:ℕ)),
    Separating.piece_value _ _ _ hL]
  rfl

theorem elliptic_bad : geometricPsi 1 [0,0,2] = 0 :=
  geometricPsi_vanish _ _ (.inr (.inr (by decide)))

theorem oriented_pair : Separating.oriented 2 [4,2] = 0 := by
  have hc : (Ioo 0 (2:ℕ)) = {1} := by decide
  have he : ((range 2).powerset.filter (0 ∈ ·)) = {{0},{0,1}} := by decide
  rw [Separating.oriented, hc, sum_singleton, show ([4,2] : List ℤ).length = 2 from rfl,
    he, sum_insert (by decide), sum_singleton]
  rw [elliptic_split _ (by norm_num), elliptic_split _ (by norm_num)]
  change _ * geometricPsi 1 [0,0,2] + _ * geometricPsi 1 [0,0] = 0
  rw [elliptic_bad, two_zero, mul_zero, mul_zero, zero_add]

theorem oriented_triple : Separating.oriented 2 [3,2,2] = 1/144 := by
  have hc : (Ioo 0 (2:ℕ)) = {1} := by decide
  have he : ((range 3).powerset.filter (0 ∈ ·)) =
      {{0},{0,1},{0,2},{0,1,2}} := by decide
  rw [Separating.oriented, hc, sum_singleton, show ([3,2,2] : List ℤ).length = 3 from rfl,
    he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [elliptic_split [3,2,2] (by norm_num)]
  change geometricPsi 1 (List.replicate 2 0 ++ [((2:ℕ):ℤ) + 1]) * ellipticPair 2 +
    (_ * geometricPsi 1 [0,0,2] + (_ * geometricPsi 1 [0,0,2] + _ * geometricPsi 1 [0,0])) = _
  rw [elliptic_one, pair_value, elliptic_bad, two_zero]
  norm_num

theorem primitive_pair : boundary geometricPsi 2 [4,2] = 11/288 := by
  rw [Loop.boundary_eq _ _ (by simp) (by norm_num), loop_pair, oriented_pair]
  norm_num

theorem primitive_triple : boundary geometricPsi 2 [3,2,2] = 5/12 := by
  rw [Loop.boundary_eq _ _ (by simp) (by norm_num), loop_triple, oriented_triple]
  norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
