import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeven
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineInterface

/-! Seven remaining genus-four boundary tests after the genus-five gluing equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant WP.Analysis.DifferentialPolynomials

theorem recover (h : Quartic.FromFive) :
    Quartic.test 8 [3] ∧ Quartic.test 8 [2,2] ∧ Quartic.test 7 [4] := by
  let P := topologicalPsiTheory
  have hp := four_four h
  refine ⟨(Tower.first_iff_pivot h).mpr hp,Tower.base.2.mpr ?_,?_⟩
  · rw [(Tower.from_five_iff.mp h).2,vanish P h]
    norm_num
  have hl : Lower P 4 := fun j hj => congrFun
    (Cubic.psi_through_three P ((Cubic.agreement_iff_pivot P).mpr hp) (g := j) (by omega))
  have he : geometricPsi 4 [0,8,4] = P.psi 4 [0,8,4] := by
    have a : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
    have b : defect P 4 [7,4] = 0 := seven_four h
    rw [geometricPsi_string 4 [8,4] (by decide),P.string 4 [8,4] (by decide)]
    norm_num [Finset.sum_range_succ,sub_eq_zero.mp a,sub_eq_zero.mp b]
  change (2 * ((4 : ℕ) : ℝ) + [8,4].length - 1) * geometricPsi 4 [0,8,4] =
    boundary geometricPsi 4 [8,4]
  rw [he,lower_boundary P 4 (by decide) hl]
  exact numerical_boundary P 4 (by decide) [8,4] (by norm_num)

def Seven : Prop :=
  Quartic.test 7 [3,2] ∧ Quartic.test 6 [4,2] ∧ Quartic.test 6 [3,3] ∧
  Quartic.test 6 [3,2,2] ∧ Quartic.test 5 [4,3] ∧ Quartic.test 5 [3,3,2] ∧
  Quartic.test 5 [3,2,2,2]

theorem higher_iff_seven : Cutting.HigherBoundary ↔ Seven ∧ Quartic.FromFive := by
  rw [Tower.higher_iff_eight]
  refine ⟨fun h => ⟨h.2.1.2,h.2.2⟩,?_⟩
  rintro ⟨hs,hf⟩
  exact ⟨four_four hf,⟨(recover hf).2.2,hs⟩,hf⟩

theorem higher_iff_trimmed : Cutting.HigherBoundary ↔
    Seven ∧ Tower.test 5 [2,2] ∧ Tower.Trimmed := by
  rw [higher_iff_seven]
  refine ⟨fun h => ⟨h.1,Tower.second h.2 5 le_rfl,Tower.trimmed_of_five h.2⟩,?_⟩
  rintro ⟨hs,hb,ht⟩
  exact ⟨hs,Tower.from_five_iff.mpr
    ⟨ht,(Tower.consecutive 5 le_rfl (Tower.first ht 5 le_rfl) hb).2⟩⟩

theorem actual_dvv_iff :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Seven ∧ Tower.test 5 [2,2] ∧ Tower.Trimmed := by
  rw [Quartic.actual_dvv_iff,← Quartic.higher_iff_ten,higher_iff_trimmed]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
