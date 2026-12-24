import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAnalyticArrows

/-! Transport of all pointed analytic symmetries along a uniformization. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr
variable (ρ σ : MarkedRepresentation (actualWPPeripheral g n hr) 0)

def conjugateAut (e : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (he : ∀ j, e (marked hr j) = markedCentre ρ j) :
    PointedAut ρ ≃ PointedEquiv hr C C where
  toFun b := ⟨e.trans (b.val.trans e.symm), by
    intro j
    change e.symm (b.val (e (marked hr j))) = marked hr j
    rw [he, b.property, ← he, e.symm_apply_apply]⟩
  invFun b := ⟨e.symm.trans (b.val.trans e), by
    intro j
    change e (b.val (e.symm (markedCentre ρ j))) = markedCentre ρ j
    rw [← he, e.symm_apply_apply, b.property]⟩
  left_inv b := by
    apply Subtype.ext
    ext x : 1
    change e (e.symm (b.val (e (e.symm x)))) = b.val x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  right_inv b := by
    apply Subtype.ext
    ext x : 1
    change e.symm (e (b.val (e.symm (e x)))) = b.val x
    rw [e.symm_apply_apply, e.symm_apply_apply]

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
