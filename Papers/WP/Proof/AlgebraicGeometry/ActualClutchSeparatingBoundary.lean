import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalDilaton

/-! Remove all ordered separating contributions from the primitive descendant test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces StableReal.Joint StableReal.Joint.Descendant

variable {g j : ℕ}

theorem boundary_eq (g : ℕ) (L : List ℤ) (h : 0 < L.length) (hL : ∀ a ∈ L, 0 ≤ a) :
    boundary geometricPsi g L =
      geometricPsi (g - 1) (List.replicate 4 0 ++ L) / 12 + oriented g L := by
  rw [boundary,← ordered_eq g L hL, half g L h hL]

theorem primitive_test (g : ℕ) (L : List ℤ) (hg : 2 ≤ g) (h : 0 < L.length)
    (hL : ∀ a ∈ L, 0 ≤ a) :
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L ↔
    12 * (geometricPsi g (1 :: 0 :: L) - oriented g L) =
      geometricPsi (g - 1) (List.replicate 4 0 ++ L) := by
  have hs : WP.Stable g (0 :: L).length := by
    unfold WP.Stable
    rw [List.length_cons]
    omega
  rw [boundary_eq g L h hL,geometricPsi_dilaton g _ hs,List.length_cons,
    Nat.cast_add,Nat.cast_one]
  constructor <;> intro he <;> linarith

theorem sorted (H : ∀ (g : ℕ) (m : ℤ) (d : List ℤ),
    2 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    12 * (geometricPsi g (1 :: 0 :: L) - oriented g L) =
      geometricPsi (g - 1) (List.replicate 4 0 ++ L)) : SortedDVV := by
  apply sorted_of_boundary
  intro g m d hg hm hd he
  refine (primitive_test g ((m + 1) :: d) hg (Nat.succ_pos _) ?_).mpr (H g m d hg hm hd he)
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha'
  · omega
  exact le_trans (by decide) (hd a ha').1

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
