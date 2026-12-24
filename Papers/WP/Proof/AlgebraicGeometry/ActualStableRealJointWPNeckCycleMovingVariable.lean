import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleVariable

/-! Approximation with a positive tolerance varying on the active set. -/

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

theorem moving_variable (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] (t : Fin n) (p : Y → N₀)
    {U : Set Y} (ho : IsOpen U) (hp : ∀ y ∈ U, ContinuousAt p y ∧
      pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2)
    (hi : ∀ y ∈ U, ∃ W ∈ 𝓝 y, InjOn p W)
    (f : Y → ℂ) (hf : ∀ y ∈ U, ContinuousAt f y) (δ : Y → ℝ)
    (hd : ∀ y ∈ U, ContinuousAt δ y ∧ 0 < δ y) :
    ∃ w : Y → ℂ, ∀ y ∈ U, ContinuousAt w y ∧ ‖w y - f y‖ ≤ δ y ∧ MovingRegular hr t p w y := by
  let Good := fun b : Y → ℝ => ∀ y ∈ U, MovingRegular hr t p b y
  suffices h : ∀ x ∈ U, ∃ b : Y → ℝ, Good b ∧ 1 < b x ∧
      ∀ y ∈ U, ContinuousAt b y ∧ 0 ≤ b y ∧ (b y ≠ 0 → ‖f x - f y‖ ≤ δ y) by
    obtain ⟨w,hw⟩ := variable_approximation f Good δ h
    refine ⟨w,fun y hy => ⟨(hw y hy).1,(hw y hy).2.1,?_⟩⟩
    intro E _ _ x u hu hc m hm a ha he
    exact (hw y hy).2.2 u x hu (fun b hb => hb y hy u hu hc m hm a ha he)
  intro x hx
  obtain ⟨c,hc,L,hL,hLc⟩ :=
    moving_coordinates hr hstable t p ((ho.eventually_mem hx).mono hp)
  obtain ⟨W,hW,hp'⟩ := hi x hx
  have hh : ∀ᶠ y in 𝓝 x, ‖f x - f y‖ ≤ δ y := by
    have hsub : ContinuousAt (fun y => ‖f x - f y‖) x :=
      (continuousAt_const.sub (hf x hx)).norm
    exact (hsub.eventually_lt (hd x hx).1 (by simpa using (hd x hx).2)).mono fun _ hy => hy.le
  obtain ⟨b,hb,hb'⟩ := coordinate_bump (inter_mem (inter_mem hL hW) (inter_mem hc hh)) c
    (fun y hy => hy.2.1.1)
    (fun _ hu _ hv h => hp' hu.1.2 hv.1.2 (hLc _ hu.1.1 _ hv.1.1 h))
  refine ⟨b,?_,hb,fun y _ => ⟨(hb' y).2.1,(hb' y).1,
    fun h => ((hb' y).2.2.1 h).2.2⟩⟩
  intro y _ E _ _ z u hu hct m hm a ha he
  subst y
  rcases (hb' (u z)).2.2.2 with h|⟨hy,G,hG,h⟩
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hct.eventually h)
  have hcu : ContDiffAt ℝ 1 (c ∘ u) z := hy.2.1.2 u rfl hct m hm a ha he
  exact (hG.contDiffAt.comp z hcu).congr_of_eventuallyEq (hct.eventually h)


end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
