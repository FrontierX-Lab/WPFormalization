import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitCycles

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

theorem collision_cycles (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 ((Q).orbit ⟨i,x,hx⟩), ∀ (α : ℝ → (Q).Orbits),
      Continuous α → Function.Periodic α 1 →
      (∀ a, α a ∈ W ∧ ∃ (j : Index (families h₁)) (z : V)
        (hz : z ∈ (Q j).coordinates.domain),
        Smooth ((domains h₁).curve j z).prestable.projection ∧
        (Q).orbit ⟨j,z,hz⟩ = α a) →
      ∃ (k : ℕ) (b₁ : ℝ → V), 0 < k ∧ Continuous b₁ ∧ Function.Periodic b₁ (k : ℝ) ∧
        ∀ a, b₁ a ∈ U ∧ ∃ hb₁, (Q).orbit ⟨i,b₁ a,hb₁⟩ = α a ∧
          Smooth (Y₁ (b₁ a)).prestable.projection := by
  obtain ⟨W,hW,hl⟩ := orbit_cycles (arrows hr) hx (inter_mem hU (collision_free hr i hx t hz))
  refine ⟨W,hW,?_⟩
  intro α hc hp h
  have hs (a : ℝ) (y : V) (hy : y ∈ U₀) (he : (Q).orbit ⟨i,y,hy⟩ = α a) :
      Smooth (Y₁ y).prestable.projection := by
    obtain ⟨j,z,hz',hs',he'⟩ := (h a).2
    obtain ⟨b⟩ := ((Q).orbit_eq _ _).mp (he'.trans he.symm)
    exact smooth_transfer b hs'
  obtain ⟨k,f,hk,hf,hper,hf'⟩ := hl α hc hp
    (fun a => ⟨(h a).1,fun y hy hy' he => hy.2 (hs a y hy' he)⟩)
  refine ⟨k,f,hk,hf,hper,?_⟩
  intro a
  obtain ⟨h₁',hy,he⟩ := hf' a
  exact ⟨h₁'.1,hy,he,hs a _ hy he⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
