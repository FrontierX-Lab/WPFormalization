import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiContinue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOrbitLimit

/-! A single collision fixes the orientation in any continuous lifted family. -/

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

set_option maxHeartbeats 850000 in
-- A given family agrees with the single-node lift by uniqueness on the smooth locus.
theorem winding_single (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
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
  classical
  obtain ⟨p,hp,_⟩ := cycle_open hr i hstable hx t hz hs s he τ hτ
  obtain ⟨D,hD,hw⟩ := turn_winding hr i hstable hx t hz hs s T hT ht he τ hτ
  let d := fun y : V => if hy : y ∈ O then b ⟨y,hy⟩ else fun _ : ℝ => y
  have hd (z : O) : d z.val = b z := by simp [d,z.property]
  have hc (z : O) : Continuous (b z) := hb.comp (continuous_const.prodMk continuous_id)
  have ht' := orbit_collapses hr i hstable hx t hz hs s T hT ht he τ hτ p d hp (by
    filter_upwards [hn] with y hy hsm
    let z : O := ⟨y,hy hsm⟩
    rw [hd z]
    refine ⟨h₀ z,hc z,fun a => ?_⟩
    have h := read_turned hr i hstable t τ p hp (b z) (h₀ z) (M z) (ha z)
    exact ⟨(ha _ _).1,(ha _ _).2.choose,fun m e => h.2 m e a⟩) D hD
  filter_upwards [ht'] with y hy hsm hy'
  let z : O := ⟨y,hy'⟩
  obtain ⟨k,hk,h⟩ := hper z
  have hu (a) : b z a ∈ D := by rw [← hd z]; exact hy hsm a
  obtain ⟨H,hh,hf,hg⟩ := hw (b z) (k : ℝ) (M z) (hc z) h.self_of_nhds
    (fun a => ⟨hu a,(ha z a).2⟩)
  exact ⟨H,k,hh,by exact_mod_cast hk,hf,hg⟩
end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
