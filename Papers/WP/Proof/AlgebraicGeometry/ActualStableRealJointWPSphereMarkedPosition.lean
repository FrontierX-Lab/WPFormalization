import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthRatio

/-! The omitted point has reciprocal coordinate in the normalized four-point frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "C₅" => StableMarkedCurveFamily G₀ 0 5

theorem mark_unlabel (G : C₅) [Smooth G.prestable.projection] :
    let _ : Smooth (retainedCurve h₄ G).prestable.projection :=
      inferInstanceAs (Smooth G.prestable.projection)
    ∃ e : Surface h₅ G ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₄ (retainedCurve h₄ G),
      ∀ p, e p = forgetPoint G p := by
  let _ : Smooth (retainedCurve h₄ G).prestable.projection :=
    inferInstanceAs (Smooth G.prestable.projection)
  obtain ⟨h₁, h₂⟩ := removable_equivalence (unlabel G) ∅ finite_empty
    (fun z _ => forget_analytic G z)
  exact ⟨⟨(unlabel G).toEquiv, h₁, h₂⟩, fun _ => rfl⟩

theorem moves_position {D : U₄} [Smooth D.prestable.projection] {w : Surface h₄ D}
    {u : ℂ} (h : MovesFourth (T := D) w.point u) (ho : ∀ j, w ≠ marked h₄ j) :
    u ≠ 0 ∧ w = loc h₄ D false u⁻¹ := by
  obtain ⟨G, hG, a, hu, hw⟩ := h
  let _ : Smooth (retainedCurve h₄ G).prestable.projection := hG
  obtain ⟨k, hk⟩ := mark_unlabel G
  let e := k.trans (analyticTransport h₄ a)
  have hM (j : Fin 4) : e (marked h₅ j.succ) = marked h₄ j := by
    change analyticTransport h₄ a (k _) = _
    rw [hk]
    exact transport_marked h₄ a j
  have h₁ : e (loc h₅ G false 1) = loc h₄ D false 0 := by
    rw [loc_one, loc_zero]
    exact hM 0
  have h₂ : e (loc h₅ G true 0) = loc h₄ D false 1 := by
    rw [loc_infty, loc_one]
    exact hM 1
  have h₃ : e (loc h₅ G false u) = loc h₄ D true 0 := by
    rw [← hu, loc_infty]
    exact hM 2
  obtain ⟨q, hq⟩ := (loc_range h₄ D false w).mpr (by
    change w ≠ loc h₄ D true 0
    rw [loc_infty]
    exact ho _)
  have hn : q ≠ 0 := by
    intro hq'
    rw [hq', loc_zero] at hq
    exact ho _ hq
  have h₀ : e (loc h₅ G false 0) = loc h₄ D false q := by
    rw [loc_zero, ← hq]
    change analyticTransport h₄ a (k _) = w
    rw [hk]
    exact Surface.ext hw
  have he := cross_ratio e h₃ h₂ h₀ h₁ hn
  rw [zero_sub, zero_sub, neg_div_neg_eq, one_div] at he
  rw [he, inv_inv]
  exact ⟨inv_ne_zero hn, hq⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
