import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleActive

/-! Uniqueness of complete real lifts through free chart points. -/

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


open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource ShortExit


set_option maxHeartbeats 900000 in
-- Transport along the two dependent presentations of the source curve.
theorem free_lift_unique (b d : ℝ → V) (hb : Continuous b) (hd : Continuous d)
    (h : ∀ a, ∃ (hb : b a ∈ U₀) (hd : d a ∈ U₀),
      (Q).orbit ⟨i, b a, hb⟩ = (Q).orbit ⟨i, d a, hd⟩ ∧
        Subsingleton ((Q).curve i (b a) ⟶ (Q).curve i (b a))) (h₀ : b 0 = d 0) : b = d := by
  let S := {a | b a = d a}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨hy,_,_,hs⟩ := h a
    obtain ⟨U,hU,_,hi⟩ := separate_free (arrows hr) hy hs
    have hU' : U ∈ 𝓝 (d a) := (show b a = d a from ha) ▸ hU
    filter_upwards [(hb.continuousAt (x := a)) hU,
      (hd.continuousAt (x := a)) hU'] with u hu hv
    obtain ⟨_,_,he,_⟩ := h u
    exact hi _ hu _ hv (((Q).orbit_eq _ _).mp he)
  have hsc : IsClopen S := ⟨isClosed_eq hb hd,ho⟩
  have hs : S = univ := hsc.eq_univ ⟨0,h₀⟩
  exact funext fun a => show a ∈ S by rw [hs]; exact mem_univ _

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
