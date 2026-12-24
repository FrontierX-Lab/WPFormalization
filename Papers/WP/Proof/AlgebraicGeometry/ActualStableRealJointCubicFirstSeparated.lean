import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedNine

/-! Specialize the nine exceptional calculations using the two actual first moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set

theorem geometric_nine_of_five (h : Slope.MixedTests 5) : NineRemaining :=
  marked_nine geometric_four_four (geometric_marked 4 (by decide))
    (geometric_marked 5 (by decide)) h

theorem geometric_from_five : Quartic.FromFive ↔ Separated :=
  marked_from_five geometric_four_four (geometric_marked 4 (by decide))
    (geometric_marked 5 (by decide))

theorem geometric_dvv_iff_separated :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Separated :=
  actual_dvv_iff_from_five.trans geometric_from_five

theorem geometric_dvv_iff_remaining :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
    ∀ g : ℕ, 5 ≤ g → ∀ (m : ℤ) (d : List ℤ), 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
      (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
      (∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ m) → d ≠ [3] →
      let L := (m + 1) :: d
      (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L := by
  rw [geometric_dvv_iff_separated]
  constructor
  · exact fun h g hg m d hm hd ht hr _ => h g hg m d hm hd ht hr
  intro h g hg m d hm hd ht hr
  by_cases he : d = [3]
  · subst d
    simp only [List.sum_cons,List.sum_nil,add_zero,List.length_cons,List.length_nil,
      zero_add,Nat.reduceAdd,Nat.cast_ofNat] at ht
    have h₁ : m + 1 = 3 * (g : ℤ) - 3 := by omega
    rw [h₁]
    exact (geometric_marked_tests g hg).1
  exact h g hg m d hm hd ht hr he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
