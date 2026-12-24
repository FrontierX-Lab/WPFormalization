import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnNear

/-! Triviality of automorphisms over the punctured neighbourhood of a collision. -/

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
open Filling.Developing.Mirror

local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0


local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)

set_option maxHeartbeats 1000000 in
-- Lift in the reflected chart and then forget the arbitrary choice of marking.
theorem reflected_turns (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (J : Identification g (C₁)) (hJ : ActualReflection h₁ J) (U : Set V) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ (_ : y ∈ U₀) (h : Smooth (Y₁ y).prestable.projection)
      (m : X₀), J.proj (Y₁ y) h = π₀ m →
      ∃ (k : ℕ) (b : ℝ → V) (H : ℝ → ℂ),
        0 < k ∧ Continuous b ∧ Function.Periodic b (k : ℝ) ∧
        (∀ a, b a ∈ U ∧ b a ∈ U₀ ∧ ∃ h : Smooth (Y₁ (b a)).prestable.projection,
          J.proj (Y₁ (b a)) h = π₀ (pairTurn h₁ 0 t.succ a m)) ∧
        Continuous H ∧ (∀ a, Complex.exp (H a) = (sectionAt hr t).coord i ((R₀).symm (b a))) ∧
        ∀ a, H (a + k) = H a + (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
  obtain ⟨s,T,hT,ht,he,τ,hτ,h⟩ := reflected_projection hr J hJ
  obtain ⟨W,hW,hw⟩ := lifted_turn hr i hstable hx t hz hs s T hT ht he τ hτ U hU
  filter_upwards [turn_near hr i hstable hx t hz hs W hW s T hT ht he τ hτ]
    with y hy hu hs' m hm
  obtain ⟨u,hf⟩ := uniformizes h₁ (Y₁ y)
  have hr' := (h (Y₁ y) hs' u hf).symm.trans hm
  obtain ⟨k,b,H,hk,hb,hp,hb',hH⟩ := hw (toMarkedClass (τ u)) (hy hu hs' u hf)
  refine ⟨k,b,H,hk,hb,hp,?_,hH⟩
  intro a
  obtain ⟨h₀,h₁',hs'',v,hv,hm'⟩ := hb' a
  exact ⟨h₀,h₁',hs'',(h _ _ v hv).trans
    (hm'.trans (equal_turns hr hstable t (m := toMarkedClass (τ u)) hr' a))⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
