import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalRemoval

/-! The full coordinate depends only on the first three labels. -/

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

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine

variable (D : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth D.prestable.projection]

theorem firstThree_frame {h k} (a : actualStableSelectedMarks (three h₅) C h ⟶
    actualStableSelectedMarks (three h₅) D k) :
    a.iso.hom ≫ (frame h₅ D).iso.hom = (frame h₅ C).iso.hom := by
  let e : MarkedFamilyIso C.prestable.projection (lineStructureMorphism ℂ)
      (fun i => C.prestable.marks (three h₅ i)) (specialPoint ℂ) :=
    ⟨a.iso ≪≫ (frame h₅ D).iso, by
      rw [Iso.trans_hom, Category.assoc, (frame h₅ D).hom_over]
      exact a.hom_over, fun j => by
      rw [Iso.trans_hom, ← Category.assoc]
      exact (congrArg (fun v => v ≫ (frame h₅ D).iso.hom) (a.marks j)).trans
        ((frame h₅ D).marks j)⟩
  exact congrArg (fun f => f.iso.hom) (frame_unique h₅ C e)

theorem firstThree_loc {h k} (a : actualStableSelectedMarks (three h₅) C h ⟶
    actualStableSelectedMarks (three h₅) D k) (z : ℂ) :
    (loc h₅ C false z).point ≫ a.iso.hom = (loc h₅ D false z).point := by
  apply (cancel_mono (frame h₅ D).iso.hom).mp
  rw [Category.assoc, firstThree_frame C D a, loc_apply, loc_apply]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
