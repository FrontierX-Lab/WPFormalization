import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleProjection

/-! Near the collision only the section itself lies outside the smooth active chart. -/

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

open Filling.Developing.Mirror
local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0

theorem cycle_open (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) :
    ∃ p : V → N₀, (∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection),
      ∀ r : Raw, UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r)) ∧
      (∀ᶠ y in 𝓝 x, (F).density i t y ≠ 0 →
        ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2) := by
  have hf : (F).density i t x = 0 := by
    change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz
  obtain ⟨_,r₀,_⟩ := section_lift hr i hstable hx t hz hs univ univ_mem
  obtain ⟨p,hp⟩ := cycle_projection hr i (r₀ 0) s he τ hτ
  refine ⟨p,fun y hy hs' => (hp y hy hs').2,?_⟩
  filter_upwards [reduced_puncture hr i hx t hf hs,mark_active hr i hstable hx t hz one_pos]
    with y hy hm hn
  let _ := hy.2.mp hn
  obtain ⟨r,e⟩ := uniformizes h₁ (Y₁ y)
  obtain ⟨D,j,⟨N⟩,hb,hL,_⟩ := hm (hy.2.mp hn) r e
  obtain ⟨hc,hh⟩ := hp y hy.1 (hy.2.mp hn)
  refine ⟨hc,?_⟩
  rw [hh r e,pair_mirror s he r (τ r) (hτ _) 0 t.succ]
  exact (active_read h₁ hstable N hb _ hL).2

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
