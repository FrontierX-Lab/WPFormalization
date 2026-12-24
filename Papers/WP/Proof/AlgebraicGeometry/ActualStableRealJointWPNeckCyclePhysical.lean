import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleJoint

/-! Physical twists in a moving marked chart. -/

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


set_option maxHeartbeats 800000 in
-- The moduli congruence compares the two lifts over the physical quotient.
theorem physical_orbit (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    {Z : Type} [TopologicalSpace Z] (y : Z → V) (hy : Continuous y)
    (hu : ∀ z, y z ∈ U₀) (m : Z → Raw)
    (hm : ∀ z, ∃ _ : Smooth (Y₁(y z)).prestable.projection, UniformizedBy h₁ (Y₁(y z)) (m z))
    (ha : ∀ z, pairMoment 0 t.succ (toModuli (τ (m z))) < turnRadius ^ 2 / 2) :
    ∃ α : Z → ℝ → (Q).Orbits, Continuous (uncurry α) ∧ (∀ z, Periodic (α z) 1) ∧
      (∀ z, (Q).orbit ⟨i,y z,hu z⟩ = α z 0) ∧
      (∀ z a, ∃ r : Raw, toMarkedClass (τ r) =
        pairTurn h₁ 0 t.succ a (toMarkedClass (τ (m z))) ∧ α z a = rawPoint hr r) ∧
      ∀ z z' a, α z a = α z' 0 → ∀ d, α z' d = α z (d+a) := by
  obtain ⟨p,hp,hrp,hq⟩ := reflected_orbit hr s he τ hτ T ht hT
  let M := fun z => toMarkedClass (τ (m z))
  let r := fun z a => pairTurn h₁ 0 t.succ a (M z)
  have hq' (x y : X₀) (e : π₀ x = π₀ y) : p x = p y := by
    obtain ⟨u,hu,hp'⟩ := hrp x
    exact hp'.trans (hq y u ((congrArg (π₀) hu).trans e)).symm
  have h₀ (z) : p (r z 0) = rawPoint hr (m z) := by
    unfold r
    rw [pairTurn_zero h₁ hstable (Fin.succ_ne_zero t).symm]
    exact hq _ _ rfl
  refine ⟨fun z a => p (r z a),turn_joint hr i hstable t s T ht he τ hτ
    p hp hq' y hy hu m hm ha,?_,?_,fun z a => hrp (r z a),?_⟩
  · exact fun z a => hq' _ _ (pairTurn_periodic h₁ hstable (Fin.succ_ne_zero t).symm (M z) a)
  · intro z
    obtain ⟨_,e⟩ := hm z
    let _ : Smooth ((Q).curve i (y z)).prestable.projection := (hm z).choose
    exact ((h₀ z).trans (rawPoint_eq hr i (hu z) e rfl)).symm
  intro z z' a he' d
  obtain ⟨u,hu',hp'⟩ := hrp (r z a)
  obtain ⟨_,e⟩ := hm z'
  let _ : Smooth ((Q).curve i (y z')).prestable.projection := (hm z').choose
  have hpt : rawPoint hr u = (Q).orbit ⟨i,y z',hu z'⟩ :=
    hp'.symm.trans (he'.trans ((h₀ z').trans (rawPoint_eq hr i (hu z') e rfl)))
  obtain ⟨_,e'⟩ := rawPoint_lift hr i (hu z') hpt
  have hx' : π₀ (M z') = π₀ (r z a) :=
    (reflected_point_congr hr s T ht he τ hτ (UniformizedBy.unique h₁ _ _ e e')).trans
      (congrArg (π₀) hu')
  apply hq'
  unfold r
  rw [add_comm d,pairTurn_add h₁ hstable (Fin.succ_ne_zero t).symm]
  exact active_congr hr hstable t hx' d

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
