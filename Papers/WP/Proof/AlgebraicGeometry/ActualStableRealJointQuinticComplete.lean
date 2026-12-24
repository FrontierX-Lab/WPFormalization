import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastSolve

/-! All nine original genus-four tests follow from the unmodified genus-five tail. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant WP.Analysis.DifferentialPolynomials

theorem recover_nine (h : Quartic.FromFive) : Quartic.Nine := by
  obtain ⟨a,_,b⟩ := recover h
  obtain ⟨c,d,e,f⟩ := recover_wide h
  exact ⟨a,b,c,d,e,
    test_of_error h 6 [3,2,2] (by norm_num) (six_three_twos h),
    f,test_of_error h 5 [3,3,2] (by norm_num) (five_three_three_two h),
    test_of_error h 5 [3,2,2,2] (by norm_num) (five_three_twos h)⟩

theorem higher_iff_from_five : Cutting.HigherBoundary ↔ Quartic.FromFive := by
  rw [Quartic.higher_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨four_four h,recover_nine h,h⟩⟩

theorem boundary_iff_from_five : PrimitiveBoundary ↔ Quartic.FromFive :=
  Cutting.actual_boundary_from_three.trans higher_iff_from_five

theorem higher_iff_tail : Cutting.HigherBoundary ↔ Tower.test 5 [2,2] ∧ Tower.Trimmed := by
  rw [higher_iff_from_five]
  refine ⟨fun h => ⟨Tower.second h 5 le_rfl,Tower.trimmed_of_five h⟩,?_⟩
  rintro ⟨hb,ht⟩
  exact Tower.from_five_iff.mpr
    ⟨ht,(Tower.consecutive 5 le_rfl (Tower.first ht 5 le_rfl) hb).2⟩

theorem actual_dvv_iff_from_five :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Quartic.FromFive := by
  rw [Quartic.actual_dvv_iff,← Quartic.higher_iff_ten,higher_iff_from_five]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
