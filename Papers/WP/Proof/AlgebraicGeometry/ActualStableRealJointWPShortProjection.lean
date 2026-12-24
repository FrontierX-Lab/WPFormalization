import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortLifted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActualReflection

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

theorem reflected_projection (J : Identification g (C₁)) (hJ : ActualReflection h₁ J) :
    ∃ (s : MulAut β) (T : ℍ ≃ₜ ℍ), IsotopicToIdentity (T.trans vertical) ∧
      (∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z) ∧
      (∀ j, IsConj ((P₁).generator j)⁻¹ (s ((P₁).generator j))) ∧
      ∃ τ : Raw → Raw, (∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) ∧
        ∀ (Y : Physical.Object g (n + 1)) (h : Smooth Y.prestable.projection) (u : Raw),
          UniformizedBy h₁ Y u → J.proj Y h = toModuli (τ u) := by
  obtain ⟨T,s,hT,ht,he,τ,hτ,h⟩ := hJ
  refine ⟨s,T,hT,ht,he,τ,hτ,?_⟩
  intro Y hy u hu
  exact h _ hy u (UniformizedBy.unique h₁ _ _ (uniformizes h₁ Y).choose_spec hu)

theorem equal_turns (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    {m w : X₀} (he : π₀ m = π₀ w) (a : ℝ) :
    π₀ (pairTurn h₁ 0 t.succ a m) = π₀ (pairTurn h₁ 0 t.succ a w) := by
  obtain ⟨b,hb⟩ := ((C₁).orbit_fibres m w).mp he
  refine ((C₁).orbit_fibres _ _).mpr ⟨b,?_⟩
  exact (pairTurn_marking h₁ hstable (Fin.succ_ne_zero t).symm (C₁) b a m).trans
    (congrArg (pairTurn h₁ 0 t.succ a) hb)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
