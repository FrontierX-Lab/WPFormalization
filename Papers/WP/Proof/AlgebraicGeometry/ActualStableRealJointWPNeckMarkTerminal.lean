import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBase

/-! Transport a full tracked endpoint through the unchanged image subgroup. -/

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

open Developing WP.V5.Spectral.ActualCuspCountProof
local notation "Ref" => CompleteSurface (Subtype.val (R₁))
local notation "pr₀" => referenceProjection (R₁)
local notation "κ" j:max => referenceCentre (P₁) j

theorem tracked_terminal (E : Ref ≃ₜ M₀) (v : Raw) (G : SurfaceGroup)
    (h : G = markedImage v) (K : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G)
    (L : ℍ ≃ₜ ℍ) (hl : ∀ d : β, ∀ z, L ((d : PSL2) • z) = v.val.hom d • L z)
    (he : ∀ z, K (E (pr₀ z)) = oldPoint (linearGroup G)
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (linearGroup G) (L z))) :
    Tracked (P₁) E v := by
  subst G
  exact ⟨K,L,hl,he⟩

theorem tracked_reindex (u v : Raw) (A' : MulAut β)
    (h : ∀ d, v.val.hom d = u.val.hom (A' d)) : markedImage u = markedImage v := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  change (u.val.hom.range : Set PSL2) = v.val.hom.range
  ext b
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨A'.symm d,by rw [h,A'.apply_symm_apply]⟩
  rintro ⟨d,rfl⟩
  exact ⟨A' d,(h d).symm⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
