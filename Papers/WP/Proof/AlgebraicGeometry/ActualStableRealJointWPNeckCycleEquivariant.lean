import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRegularRead

/-! Projection of physical approximants to the positive angular character. -/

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


theorem equivariant_approximation (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] (t : Fin n) (p : Y → N₀) (b : Y → ℝ → Y)
    (f : Y → ℂ) {U : Set Y} (ho : IsOpen U)
    (hp : ∀ y ∈ U, ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2)
    (hi : ∀ y ∈ U, ∃ W ∈ 𝓝 y, InjOn p W)
    (hf : ∀ y ∈ U, ContinuousAt f y ∧ ‖f y‖ = 1)
    (hb : ∀ y ∈ U, ∀ s, ContinuousAt (uncurry b) (y, s) ∧
      (∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) s m) = p (b y s)) ∧
      (b y s ∈ U → (∀ a, b (b y s) a = b y (a + s)) ∧ f (b y s) = f y * wave s)) :
    ∃ w : Y → ℂ, ∀ y, (∃ k : ℕ, 0 < k ∧ ∀ᶠ z in 𝓝 y,
      z ∈ U ∧ Periodic (b z) (k : ℝ) ∧ ∀ s, b z s ∈ U) →
      ContinuousAt w y ∧ RegularRead hr p w y ∧ ‖w y‖ = 1 ∧ ‖w y - f y‖ ≤ 1 / 2 ∧
        ∀ s, w (b y s) = w y * wave s ∧ w (b y s) / f (b y s) = w y / f y := by
  obtain ⟨v,hv⟩ :=
    moving_approximation hr hstable t p ho hp hi f (fun y hy => (hf y hy).1) _ (by norm_num :
      (0 : ℝ) < 1 / 4)
  refine ⟨projected v b,?_⟩
  rintro y ⟨k,hk,h⟩
  obtain ⟨hy,hper,hs⟩ := h.self_of_nhds
  have hc : Continuous (v ∘ b y) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (hv _ (hs s)).1.comp
      ((hb _ hy s).1.comp (f := fun a : ℝ => (y,a)) (by fun_prop))
  have hd (s) : ‖v (b y s) - f y * wave s‖ ≤ 1 / 4 := by
    rw [← ((hb y hy s).2.2 (hs s)).2]
    exact (hv _ (hs s)).2.1
  obtain ⟨hn,hw,hw'⟩ := projected_unit v b y (hf _ hy).2 hc hk hper hd
  refine ⟨projected_continuous v b hn hk ?_,projected_regular hr t p hn hk ?_,hw,hw',?_⟩
  · filter_upwards [h] with z hz
    exact ⟨hz.2.1,fun s => (hv _ (hz.2.2 s)).1.comp (f := uncurry b) (hb z hz.1 s).1⟩
  · filter_upwards [h] with z hz
    exact ⟨hz.2.1,fun s => ⟨(hb z hz.1 s).1,(hv _ (hz.2.2 s)).1,
      (hv _ (hz.2.2 s)).2.2,(hb z hz.1 s).2.1⟩⟩
  intro s
  obtain ⟨he,he'⟩ := (hb y hy s).2.2 (hs s)
  have hm := projected_turn v b y hc hk hper s he
  exact ⟨hm,by rw [hm,he',mul_div_mul_right _ _ (wave_ne s)]⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
