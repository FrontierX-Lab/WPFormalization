import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingRetained
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveBoundary

/-! The full sum of the ordered separating boundary integrals in the descendant relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces StableReal.Joint StableReal.Joint.Descendant

variable {g j : ℕ}

def retainedList (L : List ℤ) (I : Finset ℕ) : List ℤ := 0 :: WP.selected L I

theorem retainedList_nonneg (L : List ℤ) (I : Finset ℕ) (h : ∀ a ∈ L, 0 ≤ a) :
    ∀ a ∈ retainedList L I, 0 ≤ a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha'
  · exact le_rfl
  exact h a ((WP.selected_partition_perm L I).mem_iff.mp (List.mem_append_left _ ha'))

theorem stable (L : List ℤ) (I : Finset ℕ) (h : 0 < j) :
    2 < 2 * j + ((retainedList L I).length + 1) := by
  rw [retainedList,List.length_cons]
  omega

def pieceValue (L : List ℤ) (I : Finset ℕ) (h : 0 < j ∧ j < g) : ℝ := by
  let K := Finset.range L.length \ I
  let r := stable L I h.1
  let s := stable L K (Nat.sub_pos_of_lt h.2)
  let _ := actual_compact r
  let _ := actual_compact s
  exact retainedPair r s (compactCover (comparisons r)) (compactCover (comparisons s))
    (fun a => ((retainedList L I).get a).toNat) (fun b => ((retainedList L K).get b).toNat)

theorem piece_value (L : List ℤ) (I : Finset ℕ) (h : 0 < j ∧ j < g)
    (hL : ∀ a ∈ L, 0 ≤ a) :
    pieceValue L I h =
      geometricPsi j (List.replicate 2 0 ++ WP.selected L I) *
      geometricPsi (g - j) (List.replicate 2 0 ++ WP.selected L (Finset.range L.length \ I)) := by
  unfold pieceValue
  exact retained_pair _ _ _ _ _ _ (retainedList_nonneg L I hL) (retainedList_nonneg L _ hL)

def ordered (g : ℕ) (L : List ℤ) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 g, ∑ I ∈ (Finset.range L.length).powerset,
    if h : 0 < j ∧ j < g then pieceValue L I h else 0

theorem ordered_eq (g : ℕ) (L : List ℤ) (hL : ∀ a ∈ L, 0 ≤ a) :
    ordered g L = ∑ j ∈ Finset.Ioo 0 g, cut geometricPsi g L j := by
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun I _ => ?_
  rw [dite_eq_left (Finset.mem_Ioo.mp hj),piece_value L I _ hL]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
