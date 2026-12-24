import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundActual

/-! Geometric descendants and measured volumes through genus five, with the remaining axes. -/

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
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

theorem geometric_psi_through_five {g : ℕ} (hg : g ≤ 5) :
    geometricPsi g = topologicalPsiTheory.psi g := by
  rcases hg.eq_or_lt with rfl|ht
  · exact funext (FifthAxis.agreement geometric_fifth_gap)
  exact geometric_psi_through_four (by omega)

theorem geometric_dvv_through_five {g : ℕ} (hg : g ≤ 5)
    (pivot : ℕ) (d : List ℤ) (h₀ : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  have hw {k : ℕ} (hk : k ≤ 5) (e : List ℤ) :
      weighted geometricPsi k e = weighted topologicalPsiTheory.psi k e :=
    congrArg (doubleWeight e * ·) (congrFun (geometric_psi_through_five hk) e)
  rw [hw hg,topologicalPsiTheory.dvv g pivot d h₀ hc,dvvRHS,dvvRHS]
  simp only [hw hg,hw (show g - 1 ≤ 5 by omega)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hj' : j ≤ g := Finset.mem_range_succ_iff.mp hj
  rw [hw (hj'.trans hg),hw ((Nat.sub_le _ _).trans hg)]

theorem geometric_volume_through_five {g n : ℕ} (hg : g ≤ 5) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  measured_of_agreement topologicalPsiTheory (geometric_psi_through_five hg) hs L hL

theorem geometric_dvv_iff_high_axes :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      ∀ g : ℕ, 6 ≤ g → AxisBound.Tests g := by
  rw [AxisBound.geometric_dvv_iff_axes,and_iff_right geometric_fifth_gap]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
