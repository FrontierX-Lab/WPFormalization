import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameAction

/-! The isomorphism of the three retained points from both projective frames. -/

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

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine

variable {B S : Scheme.{0}} (F : StableMarkedCurveFamily B 0 (qₙ + 4))
  (p q : G₀ ⟶ B) (s : S ⟶ B) (r : unit B ≅ markedCotangent F 0)
local notation "K" a:max => cartesianStableFamily F a
local notation "π" a:max => pullback.fst F.prestable.projection a

theorem firstThree_stable : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks (three (stable_count (qₙ + 1))) C) := by
  let _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  exact actualSelectedThreeStable (𝟙 G₀) (three (stable_count (qₙ + 1))) C
    (actualMarkedIrreducibleFibres_of_smooth (𝟙 G₀) C)

def normalized_iso (D : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth D.prestable.projection] :
    actualStableSelectedMarks (three (stable_count (qₙ + 1))) C (firstThree_stable C) ⟶
      actualStableSelectedMarks (three (stable_count (qₙ + 1))) D (firstThree_stable D) := by
  refine ⟨(frame h₅ C).iso ≪≫ (frame h₅ D).iso.symm, ?_, fun j => ?_⟩
  · change ((frame h₅ C).iso.hom ≫ (frame h₅ D).iso.inv) ≫ D.prestable.projection =
      C.prestable.projection
    have hd : (frame h₅ D).iso.inv ≫ D.prestable.projection = lineStructureMorphism ℂ :=
      (Iso.inv_comp_eq _).mpr (frame h₅ D).hom_over.symm
    rw [Category.assoc, hd, (frame h₅ C).hom_over]
  · change C.prestable.marks (three (stable_count (qₙ + 1)) j) ≫
      (frame h₅ C).iso.hom ≫ (frame h₅ D).iso.inv = D.prestable.marks (three (stable_count (qₙ +
        1)) j)
    rw [← Category.assoc, (frame h₅ C).marks, ← (frame h₅ D).marks,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
