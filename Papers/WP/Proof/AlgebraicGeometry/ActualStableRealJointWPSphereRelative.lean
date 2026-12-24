import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! Normalize the same three sections on a smooth parameter family and its point fibres. -/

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

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

theorem frame_unique (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
    (a : MarkedFamilyIso C.prestable.projection (lineStructureMorphism ℂ)
      (fun i => C.prestable.marks (three hr i)) (specialPoint ℂ)) : a = frame hr C := by
  let _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  let F := actualStableSelectedMarks (three hr) C
    (actualSelectedThreeStable (𝟙 G₀) (three hr) C
      (actualMarkedIrreducibleFibres_of_smooth (𝟙 G₀) C))
  let H : PointedRationalStableFamily G₀ 3 :=
    ⟨F.prestable, actualStableTrinion_geometricComponentStable (𝟙 G₀) F⟩
  exact (actualGenusZeroTrinionOverField_markedIso_unique ℂ H).uniq a

variable {S : Scheme.{0}} (p : S ⟶ G₀) (F : StableMarkedCurveFamily S 0 n)
local notation "axis" => lineStructureMorphism ℂ

theorem relative_frame (hi : ActualMarkedIrreducibleFibres F) :
    ∃ a : F.prestable.curve ⟶ projectiveLine ℂ, IsPullback a F.prestable.projection axis p ∧
      ∀ j, F.prestable.marks (three hr j) ≫ a = p ≫ specialPoint ℂ j := by
  let T := actualStableSelectedMarks (three hr) F (actualSelectedThreeStable p _ F hi)
  obtain ⟨e⟩ := exists_actualStableTrinionMarkedIso p T
  let a := e.iso.hom ≫ pullback.fst axis p
  have hg : a ≫ axis = F.prestable.projection ≫ p := by
    unfold a
    rw [Category.assoc, pullback.condition, ← Category.assoc, e.hom_over]
    rfl
  refine ⟨a, IsPullback.of_iso_pullback ⟨hg⟩ e.iso rfl e.hom_over, fun i => ?_⟩
  change T.prestable.marks i ≫ e.iso.hom ≫ pullback.fst axis p = _
  rw [← Category.assoc, e.marks, WP.Geometry.RelativeP1.originalRelativeMark_fst]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
