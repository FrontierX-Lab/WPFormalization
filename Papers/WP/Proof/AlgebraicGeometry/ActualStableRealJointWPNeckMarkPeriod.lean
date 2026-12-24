import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkActive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkSwitch

/-! Read the single meridian in the same ordered-pair flow for every global mirror. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y
local notation "T₁" => Fin (WP.dimension g (n + 1))

open Filling.Developing.Mirror

theorem mark_period (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (D : ReferencePants (R₁) (P₁) g) (j : T₁) (B : BorderedWP.ClassicalFNCoordinates D 0)
    (hw : BasedWaist D j 0 t.succ) (u v : Raw) (hl : cuff D j (toMarkedClass u) < turnRadius)
    (hp : ∀ (r : MulAut β) (κ : Raw → Raw)
      (hκ : ∀ (s : Raw) b, (κ s).val.hom b = reflectingPSL (s.val.hom (r b))),
        CuffReversal D r →
          let X := classReflection r κ hκ (toMarkedClass u)
          let Y := classReflection r κ hκ (toMarkedClass v)
          Y = waistTurn B j 1 X) :
      ∀ (s : MulAut β) (T : ℍ ≃ₜ ℍ), IsotopicToIdentity (T.trans vertical) →
        (∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z) →
        (∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i))) →
        ∀ τ : Raw → Raw, (∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) →
          toMarkedClass (τ v) = pairTurn h₁ 0 t.succ 1 (toMarkedClass (τ u)) := by
  obtain ⟨H,r,ho,hH,hr',h⟩ := cuff_reversal D
  let κ : Raw → Raw := fun w => ⟨_,reversal_admissible (P₁) H r hH ho hr' w⟩
  have hk (w : Raw) b : (κ w).val.hom b = reflectingPSL (w.val.hom (r b)) := rfl
  intro s T hT ht hs τ hτ
  apply switched_pair h₁ hstable (Fin.succ_ne_zero t).symm r s H T hH ht hr' hs ho hT κ τ hk hτ
  have hx : cuff D j (toMarkedClass (κ u)) < turnRadius :=
    (reflection_cuff B r κ hk h (toMarkedClass u) j).trans_lt hl
  rw [pairTurn_eq h₁ hstable B hw _ hx]
  exact hp r κ hk h

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
