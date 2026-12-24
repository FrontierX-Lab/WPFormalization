import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapFixed

/-! The collision class is the difference of retained cotangent classes. -/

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

def retainedForm (u : Fin n) : (Y₁).closedForms 2 := cotangentForm (sourceConnections hr u.succ)

def baseForm (u : Fin n) : (Y₀).closedForms 2 := cotangentForm (connections hr u)

theorem lifted_retained (u : Fin n) : lifted hr (retainedForm hr u) = Joint.marked h₁ u.succ :=
  lifted_psi hr _

theorem localized_class (u : Fin n) (ε : ℝ) :
    represent hr (cotangentForm (localized hr u ε)) = collisionClass hr u :=
  (exceptionWeight (baseCover hr) (cover hr) (markedProjection hr) u).nearZero_class
    (sectionAt hr u) _ ε

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem localized_retained (u : Fin n) (ε : ℝ) :
    represent hr (cotangentForm (localized hr u ε)) =
      represent hr (retainedForm hr u - (M₀).closed 2 (baseForm hr u)) := by
  let _ : ∀ i, AddCommGroup ((Y₁).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₁).closedFormQuotient (2 * i)))
  rw [localized_class,map_sub,pull_form]
  exact (sub_eq_of_eq_add' (retained (connections hr) (sourceConnections hr)
    (markedProjection hr) u)).symm

theorem upper_class (w : (Y₁).closedForms 2) :
    represent h₁ (upper hr w) = (M₁).pull (lifted hr w) :=
  pull_form h₁ _

theorem upper_equal {w z : (Y₁).closedForms 2} (h : represent hr w = represent hr z) :
    represent h₁ (upper hr w) = represent h₁ (upper hr z) := by
  rw [upper_class,upper_class]
  exact congrArg (M₁).pull (promote_equal (arrows hr) (inside hr) h)

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem upper_sub (w z : (Y₁).closedForms 2) :
    represent h₁ (upper hr (w - z)) = represent h₁ (upper hr w - upper hr z) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  let _ : ∀ i, AddCommGroup ((realDiagram (comparisons h₁)).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((realDiagram (comparisons h₁)).closedFormQuotient (2 * i)))
  rw [map_sub,upper_class,upper_class,upper_class,map_sub,map_sub]

theorem upper_localized (u : Fin n) (ε : ℝ) :
    represent h₁ (upper hr (cotangentForm (localized hr u ε))) =
      represent h₁ (upper hr (retainedForm hr u) - both hr (baseForm hr u)) :=
  (upper_equal hr (localized_retained hr u ε)).trans (upper_sub hr _ _)

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem base_localized (u : Fin n) (ε : ℝ) :
    represent h₁ (cotangentForm (localized h₁ u.succ ε)) =
      represent h₁ (retainedForm h₁ u.succ - upper hr (retainedForm hr u)) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  rw [localized_retained,map_sub,map_sub,pull_form,upper_class,lifted_retained]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
