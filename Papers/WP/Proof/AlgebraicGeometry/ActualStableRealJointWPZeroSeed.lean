import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFromThree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroKappa

/-! Discharge the geometric genus-two equations using the first three measured cusp masses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace OnePoint

theorem actual_seed : Descendant.SeedIntegrals := by
  let P := topologicalPsiTheory
  have hz (n : ℕ) (hn : 0 < n) : cuspBackground (gap P) n = 0 := by
    rw [cusp_gap, Cutting.actual_cusp_kappa P hn (by unfold Stable; omega), sub_self]
  have h := first_cusp P
  obtain ⟨k,l⟩ := other_cusps P
  rw [hz 1 (by decide), mul_zero] at h
  rw [hz 2 (by decide), mul_zero] at k
  rw [hz 3 (by decide), mul_zero] at l
  have he : gap P [4] = 0 ∧ gap P [2,3] = 0 ∧ gap P [2,2,2] = 0 :=
    ⟨by linarith only [h,k,l],by linarith only [h,k,l],by linarith only [h,k,l]⟩
  rw [Descendant.seed_values]
  simp only [gap, psi_2_4, psi_2_2_3, psi_2_2_2_2, sub_eq_zero] at he
  exact he

end OnePoint

namespace Cutting

theorem geometric_dvv_two :
    ∀ (pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity 2 (d.length + 1) →
      weighted geometricPsi 2 ((pivot : ℤ) :: d) = dvvRHS geometricPsi 2 pivot d :=
  Descendant.dvv_iff_integrals.mpr OnePoint.actual_seed

theorem actual_boundary_from_three :
    Descendant.PrimitiveBoundary ↔ HigherBoundary := by
  constructor
  · intro h g m d hg
    exact h g m d (by omega)
  intro h g m d hg
  rcases hg.eq_or_lt with rfl|hgt
  · exact Descendant.boundary_iff_integrals.mpr OnePoint.actual_seed m d
  exact h g m d hgt

theorem actual_measured_from_three :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      HigherBoundary := by
  rw [volume_iff_boundary, and_iff_left actual_closed_pairing, actual_boundary_from_three]

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
