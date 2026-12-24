import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiSingle

/-! Every continuous family of lifted near-collision turns has winding one. -/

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

set_option maxHeartbeats 750000 in
-- Connectedness propagates the primitive orientation from a nearby single collision.
theorem winding_many (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (O : Set V) (hn : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O)
    (M : O → X₀) (b : O → ℝ → V) (hb : Continuous (uncurry b))
    (h₀ : ∀ z, b z 0 = z.val)
    (hper : ∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (b y) (k : ℝ))
    (ha : ∀ z a, b z a ∈ U₀ ∧
      ∃ (_ : Smooth (Y₁(b z a)).prestable.projection) (r : Raw),
        UniformizedBy h₁ (Y₁(b z a)) r ∧
        toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a (M z))) :
    ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection →
      ∀ hy : y ∈ O, UnitWinding (fun a => (sectionAt hr t).coord i
        ((R₀).symm (b ⟨y,hy⟩ a))) := by
  have hu : x ∈ (domains h₁ i).coordinates.domain := ((select hr).choose i).inside hx
  obtain ⟨S,_,hS,hsub,hsm,hnear⟩ := connected_smooth h₁ i hu hn
  let hSO : S ⊆ O := fun y hy => hsub hy (hsm y hy)
  let j : S → O := Set.inclusion hSO
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let f := fun y => (sectionAt hr t).coord i ((R₀).symm y)
  have ef : f = (F).density i t :=
    funext fun y => congrArg ((F).density i t) ((R₀).apply_symm_apply y)
  let w := fun z : S => f ∘ b (j z)
  have hc : Continuous (uncurry w) := by
    have h := hb.comp (show Continuous (fun r : S × ℝ => (j r.1,r.2)) from
      (hj.comp continuous_fst).prodMk continuous_snd)
    change Continuous (f ∘ (fun r : S × ℝ => b (j r.1) r.2))
    rw [ef]
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ((F).analytic_density i t _ (ha (j r.1) r.2).1).continuousAt.comp
      (f := fun p : S × ℝ => b (j p.1) p.2) h.continuousAt
  have hn' (z : S) (a : ℝ) : w z a ≠ 0 := by
    change f (b (j z) a) ≠ 0
    rw [ef]
    exact section_smooth_ne hr i (ha _ _).1 t (ha _ _).2.choose
  have hp (z : S) : ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (w y) (k : ℝ) := by
    obtain ⟨k,hk,h⟩ := hper (j z)
    exact ⟨k,hk,(hj.continuousAt.eventually h).mono fun _ hy a => congrArg f (hy a)⟩
  have hw : ∃ z, UnitWinding (w z) := by
    obtain ⟨y,⟨hy,hz',hs⟩,hy'⟩ := ((smooth_divisor hr i hx t hz).and_eventually
      (eventually_eventually_nhds.mpr hnear)).exists
    have hm := winding_single hr i hstable hy t hz' hs s T hT ht he τ hτ O
      (hy'.mono fun _ h h' => hSO (h h')) M b hb h₀ hper ha
    obtain ⟨u,h₁',hu',hw'⟩ := ((smooth_frequent h₁ i (((select hr).choose i).inside hy))
      |>.and_eventually (hy'.and hm)).exists
    exact ⟨⟨u,hu' h₁'⟩,hw' h₁' _⟩
  let _ := isPreconnected_iff_preconnectedSpace.mp hS.2
  filter_upwards [hnear] with y hy h _
  exact unitWinding_continuation w hc hn' hp hw ⟨y,hy h⟩
end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
