import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRegularUnit

/-! The normalized twist path is a regular physical plot. -/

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


theorem pairTurn_plot (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (m : X₀) (h : pairMoment 0 t.succ (π₀ m) < turnRadius ^ 2 / 2)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : E → ℝ} (ha : ContDiffAt ℝ 1 a x) :
    MarkedPlot hr (fun z => (T₁ t) (a z) m) x := by
  obtain ⟨D,j,⟨B⟩,hj,hl⟩ := active_frame h₁ hstable (Fin.succ_ne_zero t).symm m h
  let J := ordered (WP.dimension g (n + 1)) (.inl j)
  let p : E → Ve := fun z _ => a z
  have hp : ContDiffAt ℝ 1 p x := contDiffAt_pi.mpr fun _ => ha
  let v := fun w : Ve => (T₁ t) (w J) m
  have hv : Represented v (p x) := by
    let u := fun _ : Ve => Physical.rep m
    have hu : Regular u (p x) := fun a => Liftable.const ((Physical.rep m).val.hom a)
    let d := fun w : Ve => w J * cuff D j m
    have hd : ContDiffAt ℝ 1 d (p x) := by unfold d; fun_prop
    refine ⟨_,hu.turns B j hd,Eventually.of_forall fun w => ?_⟩
    rw [show v w = waistTurn B j (w J) m from pairTurn_eq h₁ hstable B hj m hl _]
    exact (Moves.exists_unique B j m (d w)).unique
      ⟨_,turn_eq B (Physical.rep m) j (d w),rfl⟩ (waistTurn_moves B j _ m)
  exact plot_comp hr (f := p) (represented_plot hr hv) hp

theorem pairTurn_regular {p : V → N₀} {w : V → ℂ}
    (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n) (m : X₀)
    (h : pairMoment 0 t.succ (π₀ m) < turnRadius ^ 2 / 2)
    {b : ℝ → V} {a : ℝ} (hb : ContinuousAt b a) (hw : RegularRead hr p w (b a))
    (he : ∀ᶠ s in 𝓝 a, π₀ ((T₁ t) s m) = p (b s)) :
    ContDiffAt ℝ 1 (w ∘ b) a :=
  hw b rfl hb _ (pairTurn_plot hr hstable t m h (a := id) contDiffAt_id) he

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
