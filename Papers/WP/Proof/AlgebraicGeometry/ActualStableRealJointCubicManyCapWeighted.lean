import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapBase

/-! Simultaneous restriction of the remaining caps to the first collision. -/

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


theorem lift_term (w : (realDiagram (arrows hr)).closedForms 2) :
    regard (stable_succ hr) (promote (inside hr) w) = lifted hr w := rfl

section

variable (h : 2 < 2 * g + (n + m))
local notation "hₛ" => stable_succ h
local notation "Mₛ" => MarkedMap.map (markedProjection hₛ)

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem cap_scaled {t u : Fin n} (htu : t ≠ u) (i : Fin (m + 1)) (ε r : ℝ) :
    collisionClass hₛ (old (m + 1) t) * represent hₛ
      (r • cap (m := m + 1) (n := n) hₛ i.succ u ε) =
    collisionClass hₛ (old (m + 1) t) * (Mₛ).pull
      (lifted h (r • cap h i u ε)) := by
  simp only [map_smul,pull_scalar,mul_smul_comm,cap_restrict h htu i ε ε]


set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem cap_rest (e : Fin (m + 2) ↪ Fin n) (ε : Fin (m + 2) → ℝ) (z : Fin (m + 1) → ℝ) :
    collisionClass hₛ (old (m + 1) (e 0)) * represent hₛ
      (∑ i : Fin (m + 1), z i • cap (m := m + 1) (n := n) hₛ i.succ (e i.succ) (ε i.succ)) =
    collisionClass hₛ (old (m + 1) (e 0)) * (Mₛ).pull
      (lifted h (sumCap h (rest e) (tail ε) z)) := by
  simp only [sumCap,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cap_scaled h (e.injective.ne (Fin.succ_ne_zero i).symm) i (ε i.succ) (z i)

end


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
