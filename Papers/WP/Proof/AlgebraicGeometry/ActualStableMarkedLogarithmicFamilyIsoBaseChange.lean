import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkingIdealFamilyIsoBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicComposition

/-! The logarithmic twist respects the Cartesian square of an exact
marked-family isomorphism and the original coefficient module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B C : Scheme.{0}} {g n : ℕ} {F H : StableMarkedCurveFamily B g n} (f : C ⟶ B)

private abbrev F' := cartesianStableFamily F f
private abbrev H' := cartesianStableFamily H f
private abbrev pF := pullback.fst F.prestable.projection f
private abbrev pH := pullback.fst H.prestable.projection f

private def markBaseChangeIso {E : StableMarkedCurveFamily B g n} :
    (Scheme.Modules.pullback (pullback.fst E.prestable.projection f)).obj
      (actualStableMarkingIdealModule E) ≅
    actualStableMarkingIdealModule (cartesianStableFamily E f) :=
  letI := actualStableMarkingIdealModule_baseChangeMap_isIso E f
  asIso (actualStableMarkingIdealModule_baseChangeMap E f)

private theorem twistChange_hom {E : StableMarkedCurveFamily B g n}
    {M : E.prestable.curve.Modules} {N : (cartesianStableFamily E f).prestable.curve.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst E.prestable.projection f)).obj M ≅ N) :
    (actualStableMarkedLogarithmicTwist_baseChangeIsoOf E f e).hom =
      transport (pullback.fst E.prestable.projection f) (markBaseChangeIso (E := E) f) e := by
  let Y := (cartesianStableFamily E f).prestable.curve
  let a := markBaseChangeIso (E := E) f
  change (comparison (pullback.fst E.prestable.projection f) (actualStableMarkingIdealModule E) M ≫
    (homIso Y a (Iso.refl _)).hom) ≫ (homIso Y (Iso.refl _) e).hom = _
  rw [Category.assoc, homIso_comp_hom, Iso.trans_refl, Iso.refl_trans]
  rfl

variable
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (a' : MarkedFamilyIso (H' (H := H) f).prestable.projection (F' (F := F) f).prestable.projection
    (H' (H := H) f).prestable.marks (F' (F := F) f).prestable.marks)
  (ha : a'.iso.hom ≫ pF (F := F) f = pH (H := H) f ≫ a.iso.hom)

set_option maxHeartbeats 800000 in
-- The exact Hom transport compares the two paths for each of its actual module arguments.
/-- The actual logarithmic twists commute with the Cartesian marked-family
isomorphism whenever the four exact coefficient comparisons do. -/
theorem actualStableMarkedLogarithmicTwist_familyIso_baseChange
    {M : F.prestable.curve.Modules} {N : H.prestable.curve.Modules}
    {M' : (F' (F := F) f).prestable.curve.Modules}
    {N' : (H' (H := H) f).prestable.curve.Modules}
    (u : (Scheme.Modules.pullback a.iso.hom).obj M ≅ N)
    (v : (Scheme.Modules.pullback (pH (H := H) f)).obj N ≅ N')
    (w : (Scheme.Modules.pullback (pF (F := F) f)).obj M ≅ M')
    (z : (Scheme.Modules.pullback a'.iso.hom).obj M' ≅ N')
    (hu : (inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha).app M ≪≫
      (Scheme.Modules.pullback (pH (H := H) f)).mapIso u ≪≫ v =
      (Scheme.Modules.pullback a'.iso.hom).mapIso w ≪≫ z) :
    (inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha).app
        (actualStableMarkedLogarithmicTwist F M) ≪≫
      (Scheme.Modules.pullback (pH (H := H) f)).mapIso
        (actualStableMarkedLogarithmicTwist_familyIso a M N u) ≪≫
        actualStableMarkedLogarithmicTwist_baseChangeIsoOf H f v =
    (Scheme.Modules.pullback a'.iso.hom).mapIso
      (actualStableMarkedLogarithmicTwist_baseChangeIsoOf F f w) ≪≫
      actualStableMarkedLogarithmicTwist_familyIso a' M' N' z := by
  let P := Scheme.Modules.pullback (pH (H := H) f)
  let Q := Scheme.Modules.pullback a'.iso.hom
  let τ := inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha
  let I := actualStableMarkingIdealModule F
  let J := actualStableMarkingIdealModule H
  let I' := actualStableMarkingIdealModule (F' (F := F) f)
  let J' := actualStableMarkingIdealModule (H' (H := H) f)
  let e := actualStableMarkingIdealModule_familyIso a
  let t := markBaseChangeIso (E := H) f
  let r := markBaseChangeIso (E := F) f
  let s := actualStableMarkingIdealModule_familyIso a'
  have he : τ.app I ≪≫ P.mapIso e ≪≫ t = Q.mapIso r ≪≫ s := by
    apply Iso.ext
    exact actualStableMarkingIdealModule_familyIso_baseChange f a a' ha
  have h : τ.hom.app (homSheaf F.prestable.curve I M) ≫
      P.map (transport a.iso.hom e u) ≫ transport (pH (H := H) f) t v =
    Q.map (transport (pF (F := F) f) r w) ≫ transport a'.iso.hom s z :=
    transport_pasting a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha
      (M := I) (N := M) (M₁ := J) (N₁ := N) (M₀ := I') (N₀ := M')
      (M₂ := J') (N₂ := N') e u t v r w s z he hu
  have hu' : (actualStableMarkedLogarithmicTwist_familyIso a M N u).hom =
      transport a.iso.hom e u := rfl
  have hz' : (actualStableMarkedLogarithmicTwist_familyIso a' M' N' z).hom =
      transport a'.iso.hom s z := rfl
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, twistChange_hom, hu', hz']
  exact h

end WP.AlgebraicGeometry.MarkedCurves
