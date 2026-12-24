import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstSeparated
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedFifth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentPhysical

/-! Separate the unique remaining fifth-genus coefficient from the higher boundary tests. -/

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

theorem geometric_dvv_iff_six :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
    mixedGap topologicalPsiTheory 5 [1,1] 12 = 0 ∧ ∀ g : ℕ, 6 ≤ g → Slope.MixedTests g := by
  constructor
  · intro h
    refine ⟨?_, fun g hg => geometric_dvv_iff_separated.mp h g (by omega)⟩
    have hb := higher_iff_from_five.mpr (actual_dvv_iff_from_five.mp h)
    have he := geometricPsi_compare topologicalPsiTheory (actual_boundary_from_three.mpr hb)
    have hp := FifthAxis.pivot
    rw [defect, he, sub_self] at hp
    linarith
  rintro ⟨hf, h⟩
  apply geometric_dvv_iff_separated.mpr
  intro g hg
  rcases hg.eq_or_lt with rfl | ht
  · intro m d hm hd _ _
    have hl : Descendant.Lower topologicalPsiTheory 5 :=
      fun j hj => congrFun (geometric_psi_through_four (g := j) (by omega))
    dsimp only
    rw [FifthAxis.agreement hf,Descendant.lower_boundary topologicalPsiTheory 5 (by decide) hl]
    apply Descendant.numerical_boundary topologicalPsiTheory 5 (by decide)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    exact (hd i hi).1
  exact h g ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
