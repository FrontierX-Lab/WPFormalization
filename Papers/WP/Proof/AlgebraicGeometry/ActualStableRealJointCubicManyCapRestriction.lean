import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapInvariant

/-! Disjointness of the extra term after relabelling any number of retained marks. -/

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

theorem moved_wrong (ρ : Equiv.Perm (Fin (n + 1))) {t u : Fin n} (htu : t ≠ u)
    (ht : ρ t.succ = t.succ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      collisionClass h₁ t.succ * represent h₁ ((mv₂ ρ) (wrong hr u ε)) = 0 := by
  filter_upwards [apart hr htu] with ε he
  rw [← moved_local hr ρ ht ε]
  apply separate_classes (Y₂)
  intro i x hx
  obtain ⟨j,f,hf⟩ := across_exists (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) hx
  have h := hf.self_of_nhds
  let a := cotangentForm (localized h₁ t.succ ε)
  let b := wrong hr u ε
  change movedValue (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) a.val i x = 0 ∨
    movedValue (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) b.val i x = 0
  rw [moved_read _ _ _ _ _ hx h,moved_read _ _ _ _ _ hx h]
  have hz : a.val.val j (f x) = 0 ∨ b.val.val j (f x) = 0 := he j _ h.2.1
  rcases hz with hz|hz
  · left
    rw [hz]
    rfl
  right
  rw [hz]
  rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem restriction (ρ : Equiv.Perm (Fin (n + 1))) {t u : Fin n}
    (htu : t ≠ u) (ht : ρ t.succ = t.succ) (hu : ρ u.succ = u.succ) (ε δ : ℝ) :
    collisionClass h₁ t.succ * represent h₁ ((mv₂ ρ) (exchanged hr u ε)) =
      collisionClass h₁ t.succ *
        represent h₁ (upper hr ((mv₁ ρ) (cotangentForm (localized hr u δ)))) := by
  let _ : ∀ i, AddCommGroup ((Y₂).evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup ((Y₂).closedFormQuotient (2 * i)))
  obtain ⟨r,hr'⟩ := (moved_wrong hr ρ htu ht).exists
  have hd : collisionClass h₁ t.succ * collisionClass h₁ u.succ = 0 :=
    (actualCollision h₁).cross (baseCover h₁) (cover h₁) (connections h₁)
      (sourceConnections h₁) _ _ (fun h => htu (Fin.succ_injective _ h))
  have he : represent h₁ ((mv₂ ρ)
      (exchanged hr u ε - upper hr (cotangentForm (localized hr u δ)))) =
      represent h₁ ((mv₂ ρ) (cotangentForm (localized h₁ u.succ r) - wrong hr u r)) :=
    moved_equal (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) (error_identity hr u ε δ r)
  rw [map_sub,map_sub,map_sub,map_sub,upper_moved,moved_local hr ρ hu] at he
  apply sub_eq_zero.mp
  rw [← mul_sub,he,mul_sub,hd,hr',sub_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
