import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePuncture
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableAlgebraizes

/-! Reading the reflected moduli point is continuous on the smooth chart. -/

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

theorem cycle_projection (r₀ : Raw) (s : MulAut β)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) :
    ∃ p : V → N₀, ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection),
      ContinuousAt p y ∧ ∀ r : Raw, UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r) := by
  classical
  have hv (y : V) (hs : Smooth (Y₁ y).prestable.projection) :
      ∃ r : Raw, UniformizedBy h₁ (Y₁ y) r := uniformizes h₁ (Y₁ y)
  let p : V → N₀ := fun y => if hs : Smooth (Y₁ y).prestable.projection then
    toModuli (τ (hv y hs).choose) else toModuli r₀
  have hp (y : V) (hs : Smooth (Y₁ y).prestable.projection) (r : Raw)
      (e : UniformizedBy h₁ (Y₁ y) r) : p y = toModuli (τ r) := by
    unfold p
    split_ifs
    exact Mirror.descends P₁ s τ (fun i => Or.inr (he i)) hτ _ _
      (UniformizedBy.unique h₁ _ _ (hv y hs).choose_spec e)
  refine ⟨p,fun y hy hs => ⟨?_,hp y hs⟩⟩
  have hh := smooth_chart h₁ (k := i) (((select hr).choose i).inside hy) hs
  let _ := hh.2
  obtain ⟨flow,_⟩ := Surface.Path.controlled_flow h₁ i _ hh
  have hc : Continuous (fun u : Raw => toModuli (τ u)) :=
    ((continuous_forgetMarking P₁ 0).comp continuous_quot_mk).comp (continuous_rawMirror s τ hτ)
  have hc' := hc.continuousAt.comp (flow.regular.continuous.comp
    ((R₀).symm.continuous.continuousAt (x := y)))
  apply hc'.congr_of_eventuallyEq
  filter_upwards [(R₀).symm.continuous.continuousAt.eventually flow.target] with z hz
  obtain ⟨h₀,_,e,_⟩ := hz
  have ht : ∃ _ : Smooth (Y₁ z).prestable.projection,
      UniformizedBy h₁ (Y₁ z) (flow.f ((R₀).symm z)) := by
    have aux : ∃ _ : Smooth (Y₁ ((R₀) ((R₀).symm z))).prestable.projection,
        UniformizedBy h₁ (Y₁ ((R₀) ((R₀).symm z))) (flow.f ((R₀).symm z)) := ⟨h₀,e⟩
    rwa [ContinuousLinearEquiv.apply_symm_apply] at aux
  exact hp z ht.choose _ ht.choose_spec

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
