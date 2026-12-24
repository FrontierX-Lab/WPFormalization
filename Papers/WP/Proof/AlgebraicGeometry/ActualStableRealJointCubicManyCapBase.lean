import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapCorners

/-! The full chart perturbation and its simultaneous restriction to the first collision. -/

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

theorem more (hr : 2 < 2 * g + n) (m : ℕ) : 2 < 2 * g + (n + m) := by omega

def sumCap (h : 2 < 2 * g + (n + m)) (e : Fin (m + 1) ↪ Fin n)
    (ε z : Fin (m + 1) → ℝ) : (realDiagram (arrows h)).closedForms 2 :=
  ∑ j, z j • cap h j (e j) (ε j)

def term : {m : ℕ} → (Fin m ↪ Fin n) → (Fin m → ℝ) → (Fin m → ℝ) → ClosedTwo (more hr m)
  | 0, _, _, _ => 0
  | m + 1, e, ε, z => promote (inside (more hr m)) (sumCap (more hr m) e ε z)

def bundle (e : Fin m ↪ Fin n) (ε z : Fin m → ℝ) : Transfer.State g n :=
  ⟨n + m, more hr m, old m, old_injective m, term hr e ε z⟩

def residual (e : Fin (m + 1) ↪ Fin n) (ε : Fin (m + 1) → ℝ) (z : Fin m → ℝ) :
    (realDiagram (arrows (more hr m))).closedForms 2 :=
  ∑ i : Fin m, z i • cap (more hr m) i.succ (e i.succ) (ε i.succ)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
