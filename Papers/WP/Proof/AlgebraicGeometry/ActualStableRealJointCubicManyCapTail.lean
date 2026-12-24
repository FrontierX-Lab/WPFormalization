import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapDelta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferOrdered

/-! The ordered source derivative with the full tail perturbation. -/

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

open Function Sweep WP.Analysis.DifferentialPolynomials


local notation "hₘ" => more hr m

theorem tail_gain (e : Fin (m + 1) ↪ Fin n)
    (ε : Fin (m + 1) → ℝ) (z : Fin m → ℝ) (L : Fin n → ℝ) (hL : L (e 0) = 0) (x : ℝ) :
    HasDerivAt (fun y =>
      sourceMass hₘ (old m) (term hr (rest e) (tail ε) z) L (old m (e 0)) 0 -
      sourceMass hₘ (old m) (term hr (rest e) (tail ε) z) L (old m (e 0)) (y ^ 2 / 2))
      (x * (bundle hr (rest e) (tail ε) z).mass (update L (e 0) x)) x := by
  have h := (bundle hr (rest e) (tail ε) z).gain L (e 0) hL (ε 0) x
  simp_rw [Transfer.State.mass_up] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
