import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapRestriction

/-! On the first collision all the remaining compact caps descend simultaneously. -/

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

open Drop WP.External WP.External.TopPairing Transfer Forget.Descent
open Collision (stable_succ)
attribute [local instance] finiteType

variable (hr : 2 < 2 * g + (n + m))
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "M₁" => MarkedMap.map (markedProjection h₁)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

theorem cap_first (u : Fin n) (ε : ℝ) :
    cap hr 0 u ε = -cotangentForm (localized hr (old m u) ε) := by
  rw [cap,rotate_zero]
  exact moved_refl (arrows hr) (atlas h₁) h₁ _

theorem cap_next (j : Fin (m + 1)) (u : Fin n) (ε : ℝ) :
    cap (n := n) (m := m + 1) h₁ j.succ u ε =
      -(movedClosed (arrows h₁) (atlas h₂) h₂ (liftFix0 (rotate n (m + 1) j)) 2
        (exchanged hr (old m u) ε)) := by
  rw [cap,rotate_succ,old_succ,map_neg]
  exact congrArg Neg.neg (moved_comp (arrows h₁) (atlas h₂) h₂
    (liftFix0 (rotate n (m + 1) j)) (swapFresh (n + m))
    (cotangentForm (localized h₁ (old m u).succ ε)))

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem cap_restrict {t u : Fin n} (htu : t ≠ u) (j : Fin (m + 1)) (ε δ : ℝ) :
    collisionClass h₁ (old (m + 1) t) * represent h₁ (cap (n := n) (m := m + 1) h₁ j.succ u ε) =
      collisionClass h₁ (old (m + 1) t) * (M₁).pull (lifted hr (cap hr j u δ)) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  have h := restriction hr (rotate n (m + 1) j) ((old_injective m).ne htu)
    (rotate_old j t) (rotate_old j u) ε δ
  rw [upper_class] at h
  rw [old_succ,cap_next hr,map_neg,mul_neg,h,cap,map_neg,map_neg,map_neg,mul_neg]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
