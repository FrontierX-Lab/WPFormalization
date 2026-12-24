import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleEquivariant

/-! The chart and physical quotient follow the same twisted orbit. -/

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


theorem orbit_of_projection
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (p : V → N₀)
    (hp : ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r))
    {y z : V} (hy : y ∈ U₀) (hz : z ∈ U₀)
    (hy' : Smooth (Y₁ y).prestable.projection) (hz' : Smooth (Y₁ z).prestable.projection)
    (hp' : p y = p z) : (Q).orbit ⟨i,y,hy⟩ = (Q).orbit ⟨i,z,hz⟩ := by
  obtain ⟨q,_,_,hq⟩ := reflected_orbit hr s he τ hτ T ht hT
  obtain ⟨u,hu⟩ := uniformizes h₁ (Y₁ y)
  obtain ⟨v,hv⟩ := uniformizes h₁ (Y₁ z)
  let _ : Smooth ((Q).curve i y).prestable.projection := hy'
  let _ : Smooth ((Q).curve i z).prestable.projection := hz'
  have h : toModuli (τ v) = π₀ (toMarkedClass (τ u)) :=
    (hp z hz hz' v hv).symm.trans (hp'.symm.trans (hp y hy hy' u hu))
  rw [← rawPoint_eq hr i hy hu (r := u) rfl,← rawPoint_eq hr i hz hv (r := v) rfl,
    ← hq (toMarkedClass (τ u)) u rfl,← hq _ v h]

theorem read_turned (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (τ : Raw → Raw) (p : V → N₀)
    (hp : ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r))
    {y : V} (d : ℝ → V) (h₀ : d 0 = y) (m : X₀)
    (h : ∀ a, d a ∈ U₀ ∧ ∃ (_ : Smooth (Y₁(d a)).prestable.projection) (r : Raw),
      UniformizedBy h₁ (Y₁(d a)) r ∧ toModuli (τ r) = π₀ ((T₁ t) a m)) :
    (∀ a, p (d a) = π₀ ((T₁ t) a m)) ∧ ∀ n : X₀, π₀ n = p y →
      ∀ a, π₀ ((T₁ t) a n) = p (d a) := by
  have he (a) : p (d a) = π₀ ((T₁ t) a m) := by
    obtain ⟨ha,hs,r,hf,ht⟩ := h a
    exact (hp _ ha hs _ hf).trans ht
  refine ⟨he,?_⟩
  intro q hq a
  have hh := he 0
  rw [h₀,pairTurn_zero h₁ hstable (Fin.succ_ne_zero t).symm] at hh
  exact (active_congr hr hstable t (hq.trans hh) a).trans (he a).symm

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
