import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortCycles
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFamilyOrbit

/-! Continuous families of lifted twists at a marked collision. -/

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

theorem collision_family (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ V₀ ∈ 𝓝 x, ∃ W ∈ 𝓝 ((Q).orbit ⟨i,x,hx⟩), ∀ {Z : Type} [TopologicalSpace Z]
      (u : Z → V) (α : Z → ℝ → (Q).Orbits),
      Continuous u → Continuous (uncurry α) → (∀ z, Periodic (α z) 1) →
      (∀ z, u z ∈ V₀ ∧ ∃ hu, (Q).orbit ⟨i,u z,hu⟩ = α z 0) →
      (∀ z a, α z a ∈ W ∧ ∃ (j : Index (families h₁)) (y : V)
        (hy : y ∈ (Q j).coordinates.domain),
        Smooth ((domains h₁).curve j y).prestable.projection ∧ (Q).orbit ⟨j,y,hy⟩ = α z a) →
      ∃ b : Z → ℝ → V, Continuous (uncurry b) ∧ (∀ z, b z 0 = u z) ∧
        (∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (b y) (k : ℝ)) ∧
        ∀ z a, b z a ∈ U ∧ ∃ hb, (Q).orbit ⟨i,b z a,hb⟩ = α z a ∧
          Smooth (Y₁ (b z a)).prestable.projection := by
  obtain ⟨V₀,hV,W,hW,hl⟩ :=
    orbit_family (arrows hr) hx (inter_mem hU (collision_free hr i hx t hz))
  refine ⟨V₀,hV,W,hW,?_⟩
  intro Z _ u α hu hc hp he h
  have hs (z : Z) (a : ℝ) (y : V) (hy : y ∈ U₀) (he : (Q).orbit ⟨i,y,hy⟩ = α z a) :
      Smooth (Y₁ y).prestable.projection := by
    obtain ⟨j,w,hw,hs',he'⟩ := (h z a).2
    obtain ⟨b⟩ := ((Q).orbit_eq _ _).mp (he'.trans he.symm)
    exact smooth_transfer b hs'
  obtain ⟨f,hf,h₀,hper,hf'⟩ := hl u α hu hc hp he
    (fun z a => ⟨(h z a).1,fun y hy hy' h' => hy.2 (hs z a y hy' h')⟩)
  refine ⟨f,hf,h₀,hper,?_⟩
  intro z a
  obtain ⟨h₁',hy,he'⟩ := hf' z a
  exact ⟨h₁'.1,hy,he',hs z a _ hy he'⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
