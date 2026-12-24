import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapStep

/-! Compact mass of a perturbed chart with all retained label lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}

open Drop Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing
open Collision (stable_succ)
attribute [local instance] finiteType
variable {p : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "Y₁" => realDiagram (arrows hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "W" => promote (inside hr)
local notation "d₀" => WP.dimension g n
local notation "d₁" => WP.dimension g (n + 1)
local notation "IC" => OpenSmoothChartArrows.integrateEven Y₁ d₁
  (FiniteCover.pair (arrows hr) (cover hr))

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
def evaluate (v : (Y₁).evenCohomologyRing) : ℝ := IC (v ^ (d₀ + 1)) / (d₀ + 1).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem extra_mass (a : Fin p → Fin n) (L : Fin p → ℝ) (v : (Y₁).closedForms 2) :
    actualIntegral h₁ (tagBase h₁ (Fin.succ ∘ a) ((W) v) L ^ d₁) / (d₁).factorial =
      evaluate hr (tagUpper hr a 0 L + represent hr v) := by
  let w := ((2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) + v) +
    ∑ k, (L k ^ 2 / 2) • cotangentForm (sourceConnections hr (a k).succ)
  have hu : lifted hr w = tagBase h₁ (Fin.succ ∘ a) ((W) v) L := by
    rw [tagBase]
    dsimp only [w]
    rw [map_add,map_add,map_smul,lifted_log,map_sum]
    simp_rw [map_smul,lifted_psi]
    rfl
  have hv : represent hr w = tagUpper hr a 0 L + represent hr v := by
    rw [tagUpper,map_zero,map_zero,add_zero]
    dsimp only [w]
    rw [map_add,map_add,map_smul,map_sum]
    simp_rw [map_smul]
    exact add_right_comm _ _ _
  refine (congrArg (fun a : Carrier h₁ =>
    actualIntegral h₁ (a ^ d₁) / (d₁).factorial) hu.symm).trans ?_
  refine Eq.trans ?_ (congrArg (evaluate hr) hv)
  refine (congrArg (· / ((d₁).factorial : ℝ)) (lift_integral hr w)).trans ?_
  exact congrArg (fun d : ℕ => IC (represent hr w ^ d) / d.factorial)
    (Collision.dimension_succ hr)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
