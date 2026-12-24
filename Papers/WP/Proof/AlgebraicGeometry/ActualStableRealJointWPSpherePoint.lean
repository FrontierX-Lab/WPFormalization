import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePull

/-! Read actual marked points on the relative frame without changing the chosen pullback. -/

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

variable {S T : Scheme.{0}} (p : S ⟶ G₀) (F : StableMarkedCurveFamily S 0 n)
    (w : T ⟶ S)
local notation "axis" => lineStructureMorphism ℂ
local notation "B₀" => cartesianStableFamily F w

theorem relative_point (a : (B₀).prestable.curve ⟶ projectiveLine ℂ)
    (ha : IsPullback a (B₀).prestable.projection axis (w ≫ p))
    (hb : ∀ j, (B₀).prestable.marks (three hr j) ≫ a = (w ≫ p) ≫ specialPoint ℂ j)
    (x : G₀ ⟶ S) (hx : x ≫ p = 𝟙 _) (y : G₀ ⟶ T) (hy : y ≫ w = x)
    [Smooth (cartesianStableFamily F x).prestable.projection] (k : Fin n) :
    (cartesianStableFamily F x).prestable.marks k ≫
      (frame hr (cartesianStableFamily F x)).iso.hom = y ≫ (B₀).prestable.marks k ≫ a := by
  let C := cartesianStableFamily F x
  let e := (Tail.stage F w y x hy).inv
  let f := e.iso.hom ≫ pullback.fst (B₀).prestable.projection y
  have hf : IsPullback f C.prestable.projection (B₀).prestable.projection y := by
    have hg : f ≫ (B₀).prestable.projection = C.prestable.projection ≫ y := by
      rw [← e.hom_over]
      unfold f
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      rfl
    exact IsPullback.of_iso_pullback ⟨hg⟩ e.iso rfl e.hom_over
  have hm (j : Fin n) : C.prestable.marks j ≫ f = y ≫ (B₀).prestable.marks j := by
    rw [show f = _ from rfl, ← Category.assoc, e.marks]
    exact cartesianMarks_fst _ _ _ (B₀).prestable.section_eq j
  have ht : y ≫ w ≫ p = 𝟙 _ := by rw [← Category.assoc, hy, hx]
  change C.prestable.marks k ≫ (frame hr C).iso.hom = _
  rw [frame_pull hr _ _ C y ht f hf hm a ha hb, ← Category.assoc, hm, Category.assoc]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
