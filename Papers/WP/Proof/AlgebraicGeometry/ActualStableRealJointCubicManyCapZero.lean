import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapAtlas

/-! The zero retained-length value is the compact atlas mass. -/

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

open Physical.SmoothCurves Physical.Boundary Physical.Weak

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem source_zero (N : Scalar h₁ 0) (H : Height h₁) (h : BoundedChart hr N H)
    (a : Fin p → Fin n) (t : Fin n) (w : (Y₁).closedForms 2) :
    actualIntegral h₁ (tagBase h₁ (Fin.succ ∘ a) ((W) w) 0 ^ d₁) / (d₁).factorial =
      atlasMass hr N w := by
  have hz : tagUpper hr a 0 0 + represent hr w = represent hr (ambientForm hr t 0 + w) := by
    have ht : ambientForm hr t 0 = (2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) := by
      simp [ambientForm]
    rw [ht,map_add,map_smul,tagUpper]
    simp only [map_zero,add_zero,Pi.zero_apply,zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div,zero_smul,Finset.sum_const_zero]
    rfl
  refine (extra_mass hr a 0 w).trans ((congrArg (evaluate hr) hz).trans ?_)
  refine Eq.trans ?_ (atlas_value hr N H h t w).2.symm
  exact congrArg (fun d : ℕ =>
    IC (represent hr (ambientForm hr t 0 + w) ^ d) / d.factorial)
    (Collision.dimension_succ hr).symm

local notation "hₘ" => more hr m

theorem bundle_zero (N : Scalar (stable_succ hₘ) 0) (H : Height (stable_succ hₘ))
    (h : BoundedChart hₘ N H) (e : Fin (m + 1) ↪ Fin n)
    (ε z : Fin (m + 1) → ℝ) :
    (bundle hr e ε z).mass 0 = atlasMass hₘ N (sumCap hₘ e ε z) :=
  source_zero hₘ N H h (old m) (old m (e 0)) (sumCap hₘ e ε z)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
