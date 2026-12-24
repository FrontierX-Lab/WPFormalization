import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedWaist

/-! The chosen uniformization induces an analytic marking of the old surface with a moving point. -/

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

theorem old_coordinate (B : Lift hr C) [Smooth B.source.prestable.projection]
    (u : Raw) (e : UniformizedBy h₁ B.source u) {z : Surface hr C} (hz : B.point = z.point) :
    ∃ K : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage u),
      K z = markedCentre u 0 ∧ (∀ t : Fin n, K (Surface.marked hr t) = markedCentre u t.succ) ∧
      ∀ w, K.symm w = forgetPoint hr B (e.choose.symm w) := by
  obtain ⟨T,hT,hE,hz'⟩ := old_equiv hr B
  have h : T (Surface.marked h₁ 0) = z := Surface.ext (hz'.trans hz)
  let K := T.symm.trans e.choose
  refine ⟨K,?_,fun t => ?_,fun w => hT _⟩
  · change e.choose (T.symm z) = _
    rw [← h,T.symm_apply_apply,e.choose_spec]
  change e.choose (T.symm (Surface.marked hr t)) = _
  rw [←hE,T.symm_apply_apply,e.choose_spec]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
