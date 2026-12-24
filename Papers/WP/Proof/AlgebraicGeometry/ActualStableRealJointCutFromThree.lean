import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointThreeCusps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Derive genus two before invoking the remaining geometric boundary relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem dvv_through_two (w : CuspReadings) {g : ℕ} (hg : g ≤ 2)
    (pivot : ℕ) (d : List ℤ) (h : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  have hs := OnePoint.cusp_seed w
  rcases hg.eq_or_lt with rfl|hlt
  · exact Descendant.dvv_iff_integrals.mpr hs pivot d h hc
  rw [Descendant.agree_through_two hs hg, topologicalPsiTheory.dvv g pivot d h hc]
  rw [dvvRHS, dvvRHS]
  simp only [Descendant.agree_through_two hs hg,
    Descendant.agree_through_two hs (show g-1 ≤ 2 by omega)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hjg : j ≤ g := Finset.mem_range_succ_iff.mp hj
  rw [Descendant.agree_through_two hs (hjg.trans hg),
    Descendant.agree_through_two hs ((Nat.sub_le g j).trans hg)]

def HigherBoundary : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 3 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      Descendant.boundary geometricPsi g L

theorem boundary_from_three (w : CuspReadings) :
    Descendant.PrimitiveBoundary ↔ HigherBoundary := by
  constructor
  · intro h g m d hg
    exact h g m d (by omega)
  intro h g m d hg
  rcases hg.eq_or_lt with rfl|hgt
  · exact Descendant.boundary_iff_integrals.mpr (OnePoint.cusp_seed w) m d
  exact h g m d hgt

theorem measured_from_three (w : CuspReadings) :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      HigherBoundary := by
  rw [volume_iff_boundary, and_iff_left (closed_of_readings w), boundary_from_three w]

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
