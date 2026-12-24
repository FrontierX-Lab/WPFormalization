import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreFramePull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFirstThree

/-! Induce the ordinary frame along an isomorphism preserving just the first three marks. -/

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

variable {B S T : Scheme.{0}} (F : StableMarkedCurveFamily B 0 (qₙ + 4))
  (p q : T ⟶ B) (s : S ⟶ B) (r : unit B ≅ markedCotangent F 0)
local notation "K" a:max => cartesianStableFamily F a
local notation "π" a:max => pullback.fst F.prestable.projection a

set_option maxHeartbeats 800000 in
-- Reduce the selected three markings to the universally marked conormal map.
theorem selected_action {h k} (e : actualStableSelectedMarks (three (stable_count (qₙ + 1))) (K
  p) h ⟶
    actualStableSelectedMarks (three (stable_count (qₙ + 1))) (K q) k) :
    (inducedFrame F p 0 r ≪≫ stableMarkedCotangent_iso e 0).hom =
      (framePullback p r).hom ≫ conormalMap (F.prestable.marks 0)
        ((K q).prestable.marks 0) (e.iso.inv ≫ π p) p (by
          rw [← Category.assoc, show (K q).prestable.marks 0 ≫ e.iso.inv =
            (K p).prestable.marks 0 from e.symm.marks 0]
          exact cartesianMarks_fst _ _ _ F.prestable.section_eq 0) := by
  simp only [Iso.trans_hom, inducedFrame, stableMarkedCotangent_iso,
    asIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc (obj := T.Modules)]
  unfold stableMarkedCotangent_baseChangeMap
  unfold markedCotangent
  exact congrArg (fun z => (framePullback p r).hom ≫ z)
    (conormal_post (F.prestable.marks 0) ((K p).prestable.marks 0)
      ((K q).prestable.marks 0) (π p) p (cartesianMarks_fst _ _ _ F.prestable.section_eq 0)
      e.iso.inv ((e.symm.marks 0).trans (Category.id_comp _).symm))

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
