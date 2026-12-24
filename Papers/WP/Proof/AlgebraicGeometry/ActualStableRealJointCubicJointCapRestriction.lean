import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapRetained

/-! Restriction to the first collision identifies the other, geometrically disjoint collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

local notation "Y₀" => realDiagram (comparisons hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "d₀" => WP.dimension g n
local notation "V₀" => RealModel d₀
local notation "c₀" => complexify d₀
local notation "J₀" => Index (families hr)
local notation "Q₀" => domains hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

def exchanged (u : Fin n) (ε : ℝ) : (Y₂).closedForms 2 :=
  (SW) (cotangentForm (localized h₁ u.succ ε))

theorem exchanged_retained (u : Fin n) :
    represent h₁ ((SW) (retainedForm h₁ u.succ)) = represent h₁ (retainedForm h₁ u.succ) := by
  have he := moved_marked (arrows h₁) (atlas h₂) h₂ (swapFresh n) (cover h₁)
    (sourceConnections h₁) u.succ.succ
  have hu : swapFresh n u.succ.succ = u.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
  rw [hu] at he
  exact he

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem exchanged_class (u : Fin n) (ε : ℝ) :
    represent h₁ (exchanged hr u ε) =
      represent h₁ (retainedForm h₁ u.succ) -
        represent h₁ ((SW) (upper hr (retainedForm hr u))) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  have he := moved_equal (arrows h₁) (atlas h₂) h₂ (swapFresh n) (base_localized hr u ε)
  refine he.trans ?_
  change represent h₁ ((SW) (retainedForm h₁ u.succ - upper hr (retainedForm hr u))) = _
  rw [map_sub,map_sub,exchanged_retained hr]

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem wrong_class (u : Fin n) (ε : ℝ) :
    represent h₁ (wrong hr u ε) =
      represent h₁ ((SW) (upper hr (retainedForm hr u))) -
        represent h₁ (both hr (baseForm hr u)) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  have he := moved_equal (arrows h₁) (atlas h₂) h₂ (swapFresh n) (upper_localized hr u ε)
  refine he.trans ?_
  change represent h₁ ((SW) (upper hr (retainedForm hr u) - both hr (baseForm hr u))) = _
  rw [map_sub,map_sub,both_fixed]

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem restriction {t u : Fin n} (htu : t ≠ u) (ε δ : ℝ) :
    collisionClass h₁ t.succ * represent h₁ (exchanged hr u ε) =
      collisionClass h₁ t.succ * represent h₁ (upper hr (cotangentForm (localized hr u δ))) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  obtain ⟨r,hr'⟩ := (wrong_product hr htu).exists
  rw [wrong_class,mul_sub] at hr'
  rw [exchanged_class,upper_localized,map_sub,mul_sub,mul_sub,sub_eq_zero.mp hr']
  congr 1
  rw [upper_class,lifted_retained]
  exact collision_marked h₁ t.succ u.succ (fun h => htu (Fin.succ_injective _ h))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
