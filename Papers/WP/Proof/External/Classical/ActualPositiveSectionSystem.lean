import Papers.WP.Proof.External.Classical.ActualTwistCoordinateCommutativity

/-! The positive section system of an actual sheaf and its functorial
restriction maps are linear over the original ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


theorem global_square {B : W.Modules} {f : F ⟶ G} {g : G ⟶ B} {u : F ⟶ H} {v : H ⟶ B}
    (sq : f ≫ g = u ≫ v) (x : globalSpace q F) :
    nativeMap q g 0 (nativeMap q f 0 x) = nativeMap q v 0 (nativeMap q u 0 x) := by
  rw [← global_comp, ← global_comp, sq]

def sectionSystem (q : W ⟶ Spec (CommRingCat.of K)) (hp : HasUnitFrames P)
    (p : ι → (lineDual P ⟶ unit W)) (F : W.Modules) : System K ι where
  obj n := globalSpace q ((powerStep P n).obj F)
  step n i := nativeMap q ((powerStep P n).map (mulSection (p i) F)) 0
  comm n i j v := global_square (tower_comm hp (p j) (p i) F n) v

theorem tower_natural (p : lineDual P ⟶ unit W) (g : F ⟶ G) (n : ℕ) :
    (powerStep P n).map (mulSection p F) ≫ (powerStep P (n + 1)).map g =
      (powerStep P n).map g ≫ (powerStep P n).map (mulSection p G) := by
  let B := powerStep P n
  change B.map (mulSection p F) ≫ B.map ((lineStep P).map g) = _
  rw [← B.map_comp, ← Functor.map_comp, mulSection_natural]

def sectionComparison (q : W ⟶ Spec (CommRingCat.of K)) (hp : HasUnitFrames P)
    (p : ι → (lineDual P ⟶ unit W)) (g : F ⟶ G) :
    System.Comparison (sectionSystem q hp p F) (sectionSystem q hp p G) where
  map n := nativeMap q ((powerStep P n).map g) 0
  comm n i v := global_square (tower_natural (p i) g n) v

end GradedSections
end WP.NefFoundations
