import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleProject
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePhysicalApprox

/-! The averaged unit section is differentiable on every regular physical plot. -/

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


def RegularRead {Y : Type} [TopologicalSpace Y] (p : Y → N₀)
    (w : Y → ℂ) (y : Y) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {x : E} (u : E → Y), u x = y → ContinuousAt u x →
    ∀ (m : E → X₀), MarkedPlot hr m x →
      (∀ᶠ z in 𝓝 x, π₀ (m z) = p (u z)) → ContDiffAt ℝ 1 (w ∘ u) x

theorem projected_regular {Y : Type} [TopologicalSpace Y] (t : Fin n) (p : Y → N₀)
    {f : Y → ℂ} {b : Y → ℝ → Y} {y : Y} (hn : firstMode (f ∘ b y) ≠ 0)
    {k : ℕ} (hk : 0 < k) (hp : ∀ᶠ z in 𝓝 y, Periodic (b z) (k : ℝ) ∧
      ∀ s, ContinuousAt (uncurry b) (z, s) ∧ ContinuousAt f (b z s) ∧
        MovingRegular hr t p f (b z s) ∧
        ∀ m : X₀, π₀ m = p z → π₀ ((T₁ t) s m) = p (b z s)) :
    RegularRead hr p (projected f b) y := by
  intro E _ _ _ x u hx hu m hm he
  subst y
  let v := fun z s => f (b (u z) s)
  have hh : ∀ᶠ z in 𝓝 x, Continuous (v z) ∧ Periodic (v z) (k : ℝ) := by
    filter_upwards [hu.eventually hp] with z hz
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_,fun s => congrArg f (hz.1 s)⟩
    exact (hz.2 s).2.1.comp (f := fun r => b (u z) r)
      ((hz.2 s).1.comp (f := fun r => (u z,r)) (by fun_prop))
  have hv (s : ℝ) : ContDiffAt ℝ 1 (uncurry v) (x,s) := by
    let q := fun a : E × ℝ => b (u a.1) a.2
    have h := hp.self_of_nhds.2 s
    have hc : ContinuousAt q (x,s) :=
      h.1.comp (x := (x,s)) (f := fun a : E × ℝ => (u a.1,a.2))
        ((hu.comp (f := Prod.fst) continuous_fst.continuousAt).prodMk_nhds
          continuous_snd.continuousAt)
    exact h.2.2.1 q rfl hc (m ∘ Prod.fst)
      (plot_comp hr (f := Prod.fst) hm contDiffAt_fst)
      Prod.snd contDiffAt_snd
      ((continuous_fst.continuousAt.eventually ((hu.eventually hp).and he)).mono
        (fun a ha => (ha.1.2 a.2).2.2.2 _ ha.2))
  change ContDiffAt ℝ 1 (fun z => normalized (firstMode (v z))) x
  exact (normalize_regular hn).comp x (f := fun z => firstMode (v z)) (firstMode_regular hv hk hh)

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
