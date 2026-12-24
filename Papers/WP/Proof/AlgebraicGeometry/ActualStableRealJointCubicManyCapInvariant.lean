import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapNatural

/-! Permutations fixing the two labels preserve their collision class. -/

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

local notation "mv₁" ρ:max => movedClosed (arrows hr) (atlas h₁) h₁ ρ 2
local notation "mv₂" ρ:max => movedClosed (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) 2

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

theorem stays (ρ : Equiv.Perm (Fin (n + 1))) {i : Fin (n + 1)} (hi : ρ i = i) :
    represent hr ((mv₁ ρ) (cotangentForm (sourceConnections hr i))) =
      represent hr (cotangentForm (sourceConnections hr i)) := by
  have h := moved_marked (arrows hr) (atlas h₁) h₁ ρ (cover hr) (sourceConnections hr) i
  rw [hi] at h
  exact h

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem moved_local (ρ : Equiv.Perm (Fin (n + 1))) {t : Fin n}
    (ht : ρ t.succ = t.succ) (ε : ℝ) :
    represent h₁ ((mv₂ ρ) (cotangentForm (localized h₁ t.succ ε))) =
      collisionClass h₁ t.succ := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  have ha : represent h₁ ((mv₂ ρ) (retainedForm h₁ t.succ)) =
      represent h₁ (retainedForm h₁ t.succ) :=
    stays h₁ (liftFix0 ρ) (i := t.succ.succ) (by rw [lift_succ,ht])
  have hb : represent h₁ (upper hr ((mv₁ ρ) (retainedForm hr t))) =
      represent h₁ (upper hr (retainedForm hr t)) :=
    upper_equal hr (stays hr ρ ht)
  have he := moved_equal (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) (base_localized hr t ε)
  refine he.trans ?_
  change represent h₁ ((mv₂ ρ) (retainedForm h₁ t.succ - upper hr (retainedForm hr t))) = _
  rw [map_sub,map_sub,ha,upper_moved,hb,← map_sub,← base_localized hr t ε,localized_class]

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem error_identity (u : Fin n) (ε δ r : ℝ) :
    represent h₁ (exchanged hr u ε - upper hr (cotangentForm (localized hr u δ))) =
      represent h₁ (cotangentForm (localized h₁ u.succ r) - wrong hr u r) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  rw [map_sub,map_sub,exchanged_class hr,upper_localized hr,
    base_localized hr,wrong_class hr,
    map_sub,map_sub]
  rw [sub_sub_sub_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
