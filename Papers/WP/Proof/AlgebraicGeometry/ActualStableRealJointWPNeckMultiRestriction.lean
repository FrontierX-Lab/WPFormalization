import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiTransport

/-! Restrict lifted turns to the primitive winding region. -/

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
namespace Cycles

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


open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource ShortExit

local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 M₁
local notation "B₁" => MappingClass (P₁) M₁
local notation "T₁" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "Pants" => ReferencePants (R₁) (P₁) g
local notation "Ve" => RealModel (WP.dimension g (n+1))

open Physical.Holonomy Physical.Origin.Observation

set_option maxHeartbeats 1200000 in
-- Pull the actual angular action into the finite source chart and compare both orbit lifts.
theorem winding_subfamily (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ O : Set V, IsOpen O ∧ (∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O) ∧
    ∃ (M : O → X₀) (b : O → ℝ → V), Continuous (uncurry b) ∧
      (∀ z, b z 0 = z.val) ∧
      (∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (b y) (k : ℝ)) ∧
      (∀ z a, b z a ∈ U ∧ b z a ∈ U₀ ∧
        ∃ (_ : Smooth (Y₁(b z a)).prestable.projection) (r : Raw),
          UniformizedBy h₁ (Y₁(b z a)) r ∧
          toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a (M z))) ∧
      (∀ z, UnitWinding (fun a => (sectionAt hr t).coord i ((R₀).symm (b z a)))) ∧
      ∀ z z' a, b z a = z'.val → ∀ d, b z' d = b z (d+a) := by
  obtain ⟨O,ho,hn,M,b,hb,h₀,hper,hb',hg⟩ :=
    lifted_family_nodes hr i hstable hx t hz s T hT ht he τ hτ hnear U hU
  have hw := winding_many hr i hstable hx t hz s T hT ht he τ hτ O hn M b hb h₀ hper
    (fun z a => (hb' z a).2)
  obtain ⟨L,hL,hlo,hx'⟩ := _root_.mem_nhds_iff.mp hw
  let S := O ∩ L
  let j : S → O := fun z => ⟨z.val,z.property.1⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hs : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ S := by
    filter_upwards [hn,hlo.mem_nhds hx'] with y h h' hsm
    exact ⟨h hsm,h'⟩
  refine ⟨S,ho.inter hlo,hs,M ∘ j,b ∘ j,?_,fun z => h₀ (j z),?_,fun z => hb' (j z),?_,?_⟩
  · exact hb.comp (show Continuous (fun r : S × ℝ => (j r.1,r.2)) from
      (hj.comp continuous_fst).prodMk continuous_snd)
  · intro z
    obtain ⟨k,hk,h⟩ := hper (j z)
    exact ⟨k,hk,hj.continuousAt.eventually h⟩
  · intro z
    have hsm : Smooth (Y₁ (j z).val).prestable.projection := by
      rw [← h₀ (j z)]
      exact (hb' (j z) 0).2.2.choose
    exact hL z.property.2 hsm z.property.1
  exact fun z z' => hg (j z) (j z')
end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
