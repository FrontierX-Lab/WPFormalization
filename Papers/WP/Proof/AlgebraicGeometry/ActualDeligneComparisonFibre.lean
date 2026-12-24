import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedSpanCotangentComparison

/-! The marked isomorphism on a fibre of a comparison span. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)
variable {S V W : Scheme.{0}} {g n : ℕ} {p : S ⟶ ground} {q : V ⟶ ground}
    {F : StableMarkedCurveFamily S g n} {G : StableMarkedCurveFamily V g n}
    (C : MarkedChartSpan p q F G W) (w : ground ⟶ W)

abbrev asFamilyIso {A B : StableMarkedCurveFamily W g n} (a : A ⟶ B) : A ≅ B :=
  (Groupoid.isoEquivHom _ _).symm a

abbrev spanIso := asFamilyIso C.onCartesianFamilies

theorem along_fst :
    (along (spanIso C) w).hom.iso.hom ≫ pullback.fst G.prestable.projection (w ≫ C.right) =
      (iteratedPullbackIso F.prestable.projection C.left w).inv ≫
        pullback.fst (pullback.snd F.prestable.projection C.left) w ≫
          C.onCartesianFamilies.iso.hom ≫ pullback.fst G.prestable.projection C.right := by
  let a := C.onCartesianFamilies
  let A := cartesianStableFamily F C.left
  let B := cartesianStableFamily G C.right
  let m := a.cartesian w A.prestable.section_eq B.prestable.section_eq
  let e := iteratedPullbackIso F.prestable.projection C.left w
  let f := iteratedPullbackIso G.prestable.projection C.right w
  change (e.inv ≫ m.iso.hom ≫ f.hom) ≫ pullback.fst _ _ = _
  have h := a.cartesian_hom_fst w A.prestable.section_eq B.prestable.section_eq
  change m.iso.hom ≫ pullback.fst (pullback.snd G.prestable.projection C.right) w =
    pullback.fst (pullback.snd F.prestable.projection C.left) w ≫ a.iso.hom at h
  unfold f
  rw [Category.assoc, Category.assoc, iteratedPullbackIso_fst, ← Category.assoc m.iso.hom, h,
    Category.assoc]

theorem comparison_fibre
    (a : cartesianStableFamily F (w ≫ C.left) ⟶ cartesianStableFamily G (w ≫ C.right))
    (z : (cartesianStableFamily F (w ≫ C.left)).prestable.curve ⟶ C.curve)
    (hz : z ≫ C.projection = (cartesianStableFamily F (w ≫ C.left)).prestable.projection ≫ w)
    (hl : z ≫ C.toLeft = pullback.fst F.prestable.projection (w ≫ C.left))
    (hr : z ≫ C.toRight = a.iso.hom ≫ pullback.fst G.prestable.projection (w ≫ C.right)) :
    along (spanIso C) w = asFamilyIso a := by
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · let f := F.prestable.projection
    let e := iteratedPullbackIso f C.left w
    let l := C.leftCart.isoPullback
    let r := C.rightCart.isoPullback
    have he : e.inv ≫ pullback.fst (pullback.snd f C.left) w = z ≫ l.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, ← iteratedPullbackIso_fst, Iso.inv_hom_id_assoc,
          Category.assoc, C.leftCart.isoPullback_hom_fst, hl]
      · rw [Category.assoc, pullback.condition, ← Category.assoc, ← iteratedPullbackIso_snd,
          Iso.inv_hom_id_assoc, Category.assoc, C.leftCart.isoPullback_hom_snd, hz]
        rfl
    rw [along_fst, ← Category.assoc, he]
    change (z ≫ l.hom) ≫ (l.inv ≫ r.hom) ≫ pullback.fst _ _ = a.iso.hom ≫ _
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      C.rightCart.isoPullback_hom_fst, hr]
  · exact (along (spanIso C) w).hom.hom_over.trans a.hom_over.symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne
