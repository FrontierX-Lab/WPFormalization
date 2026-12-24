import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistActual

/-! The actual geometric descendant rules and physical volume up through genus four. -/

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

theorem geometric_psi_through_four {g : ℕ} (hg : g ≤ 4) :
    geometricPsi g = topologicalPsiTheory.psi g := by
  rcases hg.eq_or_lt with rfl|ht
  · exact funext Quartic.physical_agreement
  exact psi_through_three topologicalPsiTheory
    ((agreement_iff_pivot topologicalPsiTheory).mpr geometric_four_four) (by omega)

theorem geometric_dvv_through_four {g : ℕ} (hg : g ≤ 4)
    (pivot : ℕ) (d : List ℤ) (h₀ : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  have hw {k : ℕ} (hk : k ≤ 4) (e : List ℤ) :
      weighted geometricPsi k e = weighted topologicalPsiTheory.psi k e :=
    congrArg (doubleWeight e * ·) (congrFun (geometric_psi_through_four hk) e)
  rw [hw hg,topologicalPsiTheory.dvv g pivot d h₀ hc,dvvRHS,dvvRHS]
  simp only [hw hg,hw (show g - 1 ≤ 4 by omega)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hj' : j ≤ g := Finset.mem_range_succ_iff.mp hj
  rw [hw (hj'.trans hg),hw ((Nat.sub_le _ _).trans hg)]

theorem geometric_volume_through_four {g n : ℕ} (hg : g ≤ 4) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  measured_of_agreement topologicalPsiTheory (geometric_psi_through_four hg) hs L hL

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
