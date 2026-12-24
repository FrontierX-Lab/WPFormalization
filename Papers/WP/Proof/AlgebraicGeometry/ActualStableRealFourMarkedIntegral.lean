import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedSide
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourCurvature

/-! The four-point cotangent number of the actual algebraic moduli problem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces MeasureTheory
variable {i j : Index copies} {x y : Model 1}


local notation "ι₀" => label 0
variable (R : system.Pairs)

def connections : AtlasUnion.Connections R :=
  Fin.cases (connection R) (fun k => (cover 0).cutoffs.connection R k.succ)

local notation "d₀" => (![1, 0, 0, 0] : Fin 4 → ℕ)
local notation "four" => Joint.actualMixed (g := 0) (n := 4) (by decide) 0 d₀

include R in
theorem integral_sum (n : ℕ) :
    four = integral R 0 n + integral R 1 n + integral R 2 n := by
  rw [Joint.actual_four_curvature _ R copies_atlas (cover n) (connections R),Fin.sum_univ_three]
  rfl

theorem actual_four : four = 1 := by
  have h := ((main_limit arrows).add (side_limit arrows 1 (by decide))).add
    (side_limit arrows 2 (by decide))
  have e := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall (integral_sum arrows))) h
  simpa only [add_zero] using e

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
