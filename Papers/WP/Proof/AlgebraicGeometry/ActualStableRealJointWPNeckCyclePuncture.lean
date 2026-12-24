import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleWinding
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorModuli

/-! Near a smooth retained fibre precisely the punctured chart is smooth. -/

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

theorem smooth_chart {k : Index (families hr)} {u : Model (WP.dimension g n)}
    (hu : u ∈ ((domains hr) k).coordinates.domain)
    (hs : Smooth ((domains hr).curve k u).prestable.projection) :
    (ψ₀).symm u ∈ smoothOpen hr k := by
  change _ ∧ Smooth ((domains hr).curve k ((ψ₀) ((ψ₀).symm u))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hu,hs⟩

theorem reduced_puncture (hx : x ∈ U₀) (t : Fin n)
    (hz : (F).density i t x = 0) (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∀ᶠ y in 𝓝 x, y ∈ U₀ ∧
      ((F).density i t y ≠ 0 ↔ Smooth (Y₁ y).prestable.projection) := by
  let B := (F).fixed i hx (𝟙 _)
  have ht := (B.point_eq_iff t).mpr (((F).zero_iff hr i t hx).mp hz)
  have he (j : Fin n) : ∀ᶠ y in 𝓝 x, (F).density i j y = 0 → j = t := by
    by_cases he : j = t
    · exact Eventually.of_forall fun _ _ => he
    have hn : (F).density i j x ≠ 0 := by
      intro h'
      have hj := (B.point_eq_iff j).mpr (((F).zero_iff hr i j hx).mp h')
      exact he (Orders.marks_injective (C := A (m₀ x)) (hj.symm.trans ht))
    exact (((F).analytic_density i j x hx).continuousAt.eventually_ne hn).mono
      fun _ h' he' => (h' he').elim
  have hc := smooth_chart hr ((F).mapsChart i hx) hs
  have ha := (ψ₀).symm.continuous.continuousAt.comp ((F).analytic i x hx).continuousAt
  filter_upwards [ha.eventually ((smooth_open hr _).eventually_mem hc),
    (Q i).coordinates.isOpen.eventually_mem hx,eventually_all.mpr he] with y hy hy' hj
  refine ⟨hy',fun hn => ?_,section_smooth_ne hr i hy' t⟩
  have hs' : Smooth (A (m₀ y)).prestable.projection := by
    have hh : Smooth (A ((ψ₀) ((ψ₀).symm (m₀ y)))).prestable.projection := hy.2
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hh
  let B' := (F).fixed i hy' (𝟙 _)
  apply old_smooth hr B'
  intro j h'
  have hz' := ((F).zero_iff hr i j hy').mpr ((B'.point_eq_iff j).mp h')
  exact hn ((hj j hz') ▸ hz')

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
