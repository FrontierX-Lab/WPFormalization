import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameIso

/-! The three sections determine the pullback of the projective coordinate. -/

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

variable (u : B ⟶ G₀)
local notation "axis" => lineStructureMorphism ℂ

theorem normalized_projection (a : (K s).prestable.curve ⟶ projectiveLine ℂ)
    (ha : IsPullback a (K s).prestable.projection axis (s ≫ u))
    (hb : ∀ j, (K s).prestable.marks (three (stable_count (qₙ + 1)) j) ≫ a = (s ≫ u) ≫
      specialPoint ℂ j)
    (hq : q ≫ u = 𝟙 _) (w : G₀ ⟶ S) (hw : w ≫ s = q)
    [Smooth (K q).prestable.projection] :
    ∃ v : (K q).prestable.curve ⟶ (K s).prestable.curve,
      (K q).prestable.marks 0 ≫ v = w ≫ (K s).prestable.marks 0 ∧
      v ≫ a = (frame h₅ (K q)).iso.hom ∧ v ≫ π s = π q := by
  let C := cartesianStableFamily F q
  let e := (Tail.stage F s w q hw).inv
  let f := e.iso.hom ≫ pullback.fst (K s).prestable.projection w
  have hf : IsPullback f C.prestable.projection (K s).prestable.projection w := by
    have hg : f ≫ (K s).prestable.projection = C.prestable.projection ≫ w := by
      rw [← e.hom_over]
      unfold f
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      rfl
    exact IsPullback.of_iso_pullback ⟨hg⟩ e.iso rfl e.hom_over
  have hm (j : Fin (qₙ + 4)) : C.prestable.marks j ≫ f = w ≫ (K s).prestable.marks j := by
    rw [show f = _ from rfl, ← Category.assoc, e.marks]
    exact cartesianMarks_fst _ _ _ (K s).prestable.section_eq j
  have ht : w ≫ s ≫ u = 𝟙 _ := by rw [← Category.assoc, hw, hq]
  refine ⟨f, hm 0, (frame_pull h₅ _ _ C w ht f hf hm a ha hb).symm, ?_⟩
  unfold f
  rw [Category.assoc]
  exact Tail.stage_inv F s w q hw

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
