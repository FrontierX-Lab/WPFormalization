import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalChartMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRigidity

/-! Pointed analytic equivalences in genus zero are exactly the actual algebraic arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


variable {C} {C' : StableMarkedCurveFamily G₀ 0 n} [Smooth C'.prestable.projection]
variable (e : PointedEquiv hr C C')

theorem fixed (z : ℂ) : chartwise hr e false z = z :=
  reciprocal_rigidity _ _ _ (chartwise_diff hr e false)
    (chartwise_diff hr e true 0).continuousAt (chartwise_diff hr (reverse hr e) true 0)
    (chartwise_zero hr e false) (chartwise_one hr e) (chartwise_zero hr e true)
    (chartwise_zero hr (reverse hr e) true) (chartwise_left hr e true)
    (chartwise_reciprocal hr e) z

theorem frame_natural (x : Surface hr C) :
    x.point ≫ (frame hr C).iso.hom = (e.val x).point ≫ (frame hr C').iso.hom := by
  rcases cover hr C x with ⟨z, rfl⟩ | rfl
  · rw [← chartwise_spec, fixed, loc_apply, loc_apply]
  · rw [base, loc_apply, loc_apply]

theorem induced (x : Surface hr C) :
    x.point ≫ ((frame hr C).trans (frame hr C').symm).iso.hom = (e.val x).point := by
  change x.point ≫ (frame hr C).iso.hom ≫ (frame hr C').iso.inv = _
  rw [← Category.assoc, frame_natural hr e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Sphere

variable {C} {C' : StableMarkedCurveFamily G₀ 0 n} [Smooth C'.prestable.projection]

theorem genusZero_analytify_surjective :
    Function.Surjective (fun a : C ⟶ C' => analytify hr a) := by
  intro e
  let i := (Sphere.frame hr C).trans (Sphere.frame hr C').symm
  let a : C ⟶ C' := ⟨i.iso, i.hom_over, fun j =>
    (Sphere.induced hr e (marked hr j)).trans (congrArg Surface.point (e.property j))⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  ext x : 1
  exact Surface.ext (Sphere.induced hr e x)

def genusZero_pointedEquiv : (C ⟶ C') ≃ PointedEquiv hr C C' :=
  Equiv.ofBijective (fun a : C ⟶ C' => analytify hr a)
    ⟨analytify_injective hr, genusZero_analytify_surjective hr⟩

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
