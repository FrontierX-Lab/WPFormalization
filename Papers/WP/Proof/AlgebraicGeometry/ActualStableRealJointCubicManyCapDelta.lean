import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferMass

/-! First finite difference of the simultaneous compact mass. -/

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

theorem move_products {B : Type} [CommRing B] (A L : B)
    {D a b : B} (h : D * a = D * b) :
    D * ((A + L) + a) = D * ((A + b) + L) := by
  rw [add_right_comm,mul_add,mul_add,mul_add,mul_add,h]


set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem tag_delta (a : Fin p → Fin n) (L : Fin p → ℝ) (i : Fin n)
    (v : (Y₁).closedForms 2) (w : ClosedTwo hr)
    (h : collisionClass hr i * represent hr v = collisionClass hr i * (M₀).pull (regard hr w))
    (r : ℝ) :
    evaluate hr ((tagUpper hr a 0 L + represent hr v) + (0 : ℝ) • (-collisionClass hr i)) -
      evaluate hr ((tagUpper hr a 0 L + represent hr v) + r • (-collisionClass hr i)) =
      sourceMass hr a w L i 0 - sourceMass hr a w L i r := by
  have he : collisionClass hr i * (tagUpper hr a 0 L + represent hr v) =
      collisionClass hr i * tagUpper hr a w L := by
    rw [tagUpper,tagUpper,map_zero,map_zero,add_zero]
    exact @move_products _ (Y₁).evenCohomologyCommRing _ _ _ _ _ h
  unfold evaluate sourceMass
  have hd := @norm_diff _ (Y₁).evenCohomologyCommRing (Y₁).evenCohomologyAlgebra
    IC _ _ _ he (d₀ + 1) r
  simpa only [neg_sub] using congrArg Neg.neg hd

local notation "hₘ" => more hr m

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.

theorem mass_cons (e : Fin (m + 1) ↪ Fin n)
    (ε : Fin (m + 1) → ℝ) (z : Fin m → ℝ) (L : Fin n → ℝ) (r : ℝ) :
    (bundle hr e ε (Fin.cons (α := fun _ => ℝ) r z)).mass L =
      evaluate hₘ ((tagUpper hₘ (old m) 0 L + represent hₘ (residual hr e ε z)) +
        r • (-collisionClass hₘ (old m (e 0)))) := by
  refine (extra_mass hₘ (old m) L
    (sumCap hₘ e ε (Fin.cons (α := fun _ => ℝ) r z))).trans ?_
  apply congrArg (evaluate hₘ)
  rw [sumCap,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,map_add,cap_first,map_smul,map_neg,localized_class]
  exact (add_assoc _ _ _).symm.trans (add_right_comm _ _ _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
