import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionMotion

/-! Movement of a section on a trivialized old curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

variable (hr : 2 < 2 * g + n) (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]

def removed : Family g n := ⟨A.base,A.noetherian,A.ground,(drop hr A).old⟩

def mark : A.base ⟶ (removed hr A).family.prestable.curve :=
  A.family.prestable.marks 0 ≫ (drop hr A).c

theorem mark_base : mark hr A ≫ (removed hr A).family.prestable.projection = 𝟙 _ := by
  change (A.family.prestable.marks 0 ≫ (drop hr A).c) ≫ (drop hr A).old.prestable.projection = _
  rw [Category.assoc,(drop hr A).over_base,A.family.prestable.section_eq]

abbrev MovingMark (F : StableMarkedCurveFamily k g n) (y : D ⟶ A.base) :=
  Moves F (removed hr A) y (y ≫ mark hr A)

theorem motion {F : StableMarkedCurveFamily k g n}
    (u : (drop hr A).old ⟶ cartesianStableFamily F A.ground) (y : D ⟶ A.base)
    (hy : y ≫ A.ground = Jet.base)
    (hn : let a := y ≫ mark hr A ≫ u.iso.hom ≫ pullback.fst F.prestable.projection A.ground
          a ≠ Jet.base ≫ red ≫ a) :
    MovingMark hr A F y := by
  let E := (drop hr A).old
  let C : MarkedChartSpan (𝟙 k) A.ground F E A.base := {
    curve := E.prestable.curve
    projection := E.prestable.projection
    left := A.ground
    right := 𝟙 _
    comm := (Category.comp_id _).trans (Category.id_comp _).symm
    toLeft := u.iso.hom ≫ pullback.fst F.prestable.projection A.ground
    toRight := 𝟙 _
    leftCart := (FreshMark.ofMarkedIso (F := F) (b := A.ground) u).1
    rightCart := IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
    marks := E.prestable.marks
    section_eq := E.prestable.section_eq
    leftMarks := (FreshMark.ofMarkedIso (F := F) (b := A.ground) u).2
    rightMarks := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  let v := pullback.lift (y ≫ mark hr A) (𝟙 D)
    (show (y ≫ mark hr A) ≫ E.prestable.projection = 𝟙 _ ≫ y by
      rw [Category.assoc,show mark hr A ≫ E.prestable.projection = 𝟙 _ from mark_base hr A,
        Category.comp_id,Category.id_comp])
  refine ⟨C.reindex y,v,hy,Category.comp_id _,pullback.lift_snd _ _ _,?_,?_⟩
  · change v ≫ pullback.fst E.prestable.projection y ≫ 𝟙 _ = _
    rw [Category.comp_id,pullback.lift_fst]
  change v ≫ pullback.fst E.prestable.projection y ≫ C.toLeft ≠
    Jet.base ≫ red ≫ v ≫ pullback.fst E.prestable.projection y ≫ C.toLeft
  rw [← Category.assoc v,pullback.lift_fst,Category.assoc]
  exact hn

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
