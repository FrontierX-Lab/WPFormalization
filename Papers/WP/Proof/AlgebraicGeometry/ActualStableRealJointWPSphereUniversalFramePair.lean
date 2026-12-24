import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameAction

/-! A relative frame coefficient for three fixed sections. -/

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

variable (g : S ⟶ B)
    (f : (cartesianStableFamily F s).prestable.curve ⟶ F.prestable.curve)
    (h : (cartesianStableFamily F s).prestable.marks 0 ≫ f = g ≫ F.prestable.marks 0)

def relative_coefficient : Γ(S, ⊤) :=
  unitCoefficient (((framePullback g r).hom ≫
    conormalMap (F.prestable.marks 0) ((cartesianStableFamily F s).prestable.marks 0) f g h) ≫
      (inducedFrame F s 0 r).inv)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
-- The two pullbacks range over different collections of marks.
theorem relative_pull {h₁ h₂} (e : actualStableSelectedMarks (three (stable_count (qₙ + 1))) (K
  p) h₁ ⟶
    actualStableSelectedMarks (three (stable_count (qₙ + 1))) (K q) h₂)
    (w : G₀ ⟶ S) (hw : w ≫ g = p) (hw' : w ≫ s = q)
    (v : (K q).prestable.curve ⟶ (K s).prestable.curve)
    (hv : (K q).prestable.marks 0 ≫ v = w ≫ (K s).prestable.marks 0)
    (hl : v ≫ f = e.iso.inv ≫ π p) (hr : v ≫ π s = π q) :
    complexPointEval w (relative_coefficient F s r g f h) =
      AtMark.frameFactor (asIso e) (fibreFrame p r) (fibreFrame q r) := by
  have he : w.appTop (relative_coefficient F s r g f h) =
      unitCoefficient ((inducedFrame F p 0 r ≪≫ stableMarkedCotangent_iso e 0).hom ≫
        (inducedFrame F q 0 r).inv) := by
    apply coefficient_pull w _ _ _ _ (conormalMap _ _ v w hv)
    · rw [selected_action]
      exact paste_frame_eq _ _ _ _ _ _ _ _ hv r hl hw _
    · simp only [inducedFrame, Iso.trans_hom, asIso_hom]
      unfold stableMarkedCotangent_baseChangeMap
      exact paste_frame_eq _ _ _ _ _ _ _ _ hv r hr hw' _
  unfold AtMark.frameFactor
  rw [asIso_hom, ← Iso.trans_assoc]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (w.appTop (relative_coefficient F s r g f h)) = _
  rw [he]
  rfl

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
