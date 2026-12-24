import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFramePair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreUniversalValue

/-! The changing universal frame is read from an actual algebraic section. -/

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
-- Compare the original marked fibre with the three selected points on both sides.
theorem normalized_section [Smooth (K p).prestable.projection]
    (a : (K s).prestable.curve ⟶ projectiveLine ℂ)
    (ha : IsPullback a (K s).prestable.projection axis (s ≫ u))
    (hb : ∀ j, (K s).prestable.marks (three (stable_count (qₙ + 1)) j) ≫ a = (s ≫ u) ≫
      specialPoint ℂ j) :
    ∃ z : Γ(S, ⊤), ∀ (q : G₀ ⟶ B) [Smooth (K q).prestable.projection], q ≫ u = 𝟙 _ →
      ∀ w : G₀ ⟶ S, w ≫ s = q →
        normalizedScale (K q) (fibreFrame q r) =
          complexPointEval w z * normalizedScale (K p) (fibreFrame p r) := by
  let g := (s ≫ u) ≫ p
  let f := a ≫ (frame h₅ (K p)).iso.inv ≫ π p
  have h : (K s).prestable.marks 0 ≫ f = g ≫ F.prestable.marks 0 := by
    unfold f g
    have he : (K s).prestable.marks 0 ≫ a = (s ≫ u) ≫ specialPoint ℂ 0 := hb 0
    have hj : (K p).prestable.marks 0 ≫ (frame h₅ (K p)).iso.hom =
        specialPoint ℂ 0 := (frame h₅ (K p)).marks 0
    rw [← Category.assoc, he, ← hj, Category.assoc, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc]
    exact congrArg (fun l => s ≫ u ≫ l) (cartesianMarks_fst _ _ _ F.prestable.section_eq 0)
  refine ⟨relative_coefficient F s r g f h, ?_⟩
  intro q hq h₀ w hw
  obtain ⟨v, hv, hv', hr⟩ := normalized_projection F q s u a ha hb h₀ w hw
  have h₁ : w ≫ g = p := by
    unfold g
    rw [← Category.assoc, ← Category.assoc, hw, h₀, Category.id_comp]
  have hl : v ≫ f = (normalized_iso (K p) (K q)).iso.inv ≫ π p := by
    unfold f
    rw [← Category.assoc, hv', ← Category.assoc]
    rfl
  rw [relative_pull F p q s r g f h (normalized_iso (K p) (K q)) w h₁ hw v hv hl hr]
  exact normalizedScale_change _ _ _ _ _

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
