import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiTransport

/-! Lift comparison at arbitrary nodal collisions. -/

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

set_option maxHeartbeats 1100000 in
-- Compare complete lifts from overlapping domains; both projections are evaluated on the atlas.
theorem smaller_window_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
    (p : V → N₀) (O : Set V)
    (hn : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O)
    (hp : ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r))
    (hf : ∀ y ∈ O, Subsingleton ((Q).curve i y ⟶ (Q).curve i y))
    (b : V → ℝ → V) (hb : ∀ y ∈ O, b y 0 = y ∧ Continuous (b y) ∧
      ∀ a, b y a ∈ U₀ ∧ Smooth (Y₁(b y a)).prestable.projection ∧
      ∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) a m) = p (b y a)) :
    ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection →
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ z in 𝓝 y, z ∈ O ∧ Periodic (b z) (k : ℝ) ∧ ∀ s, b z s ∈ O := by
  let L := {y : V | Smooth (Y₁ y).prestable.projection → y ∈ O}
  obtain ⟨S,hS,hnear,M,d,hd,h₀,hper,hs',_⟩ :=
    lifted_family_nodes hr i hstable hx t hz s T hT ht he τ hτ hnear L hn
  have hd' (z : S) (a : ℝ) : d z a ∈ O := (hs' z a).1 (hs' z a).2.2.choose
  have hdo (z : S) : z.val ∈ O := h₀ z ▸ hd' z 0
  have eq (z : S) : d z = b z.val := by
    obtain ⟨e,hc,ht'⟩ := hb _ (hdo z)
    have hq := (read_turned hr i hstable t τ p hp (d z) (h₀ z) (M z)
      (fun a => (hs' z a).2)).1
    have hm : π₀ (M z) = p z.val := by
      have := hq 0
      rw [h₀,pairTurn_zero h₁ hstable (Fin.succ_ne_zero t).symm] at this
      exact this.symm
    refine free_lift_unique hr i _ _
      (hd.comp (continuous_const.prodMk continuous_id)) hc ?_ ((h₀ z).trans e.symm)
    intro a
    obtain ⟨_,hy,hy'⟩ := hs' z a
    obtain ⟨hu,hu',hq'⟩ := ht' a
    exact ⟨hy,hu,orbit_of_projection hr i s T hT ht he τ hτ p hp hy hu hy'.choose hu'
      ((hq a).trans (hq' (M z) hm)),hf _ (hd' z a)⟩
  filter_upwards [hnear] with y hy hsm
  let z : S := ⟨y,hy hsm⟩
  obtain ⟨k,hk,hper'⟩ := hper z
  refine ⟨k,hk,?_⟩
  change ∀ᶠ u in 𝓝 z.val, u ∈ O ∧ Periodic (b u) (k : ℝ) ∧ ∀ s, b u s ∈ O
  rw [← hS.isOpenEmbedding_subtypeVal.map_nhds_eq,Filter.eventually_map]
  exact hper'.mono fun u hh => ⟨hdo u,(eq u) ▸ hh,(eq u) ▸ hd' u⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
