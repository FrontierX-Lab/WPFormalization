import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreLift

/-! The fixed-base contraction is unchanged off its exceptional fibre. -/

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

variable {X Y S T : Scheme.{0}}

theorem change_point {p : X ⟶ Y} {s : k ⟶ X} {i : X ⟶ S} {j : Y ⟶ T} {f : S ⟶ T}
    (H : IsPullback p i j f) (hp : PointOrLine f (s ≫ i)) : PointOrLine p s := by
  have he : (s ≫ p) ≫ j = (s ≫ i) ≫ f := by rw [Category.assoc, H.w, Category.assoc]
  rcases hp with h|⟨u,h⟩
  · left
    apply IsPullback.of_right _ (Category.id_comp _).symm H.flip
    rw [he]
    exact h
  let b := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ
  have ht : (b ≫ s ≫ p) ≫ j = u ≫ f := by
    rw [Category.assoc,he]
    exact h.w.symm
  let v := H.lift _ _ ht
  have hv : v ≫ p = b ≫ s ≫ p := H.lift_fst _ _ _
  have hu : v ≫ i = u := H.lift_snd _ _ _
  right
  refine ⟨v,IsPullback.of_right ?_ hv H.flip⟩
  rw [he,hu]
  exact h

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

abbrev origin : B.source.prestable.curve ⟶ B.A.family.prestable.curve :=
  pullback.fst B.A.family.prestable.projection B.x

abbrev previous : F.prestable.curve ⟶ (drop hr B.A).old.prestable.curve :=
  B.toOld.iso.inv ≫ pullback.fst (drop hr B.A).old.prestable.projection B.x

theorem square : IsPullback B.contract B.origin B.previous (drop hr B.A).c := by
  let D := drop hr B.A
  exact (fibreMap_pullback B.x D.c D.over_base).of_iso
    (Iso.refl _) B.toOld.iso (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom,Category.id_comp]) (by simp)
    (by rw [previous,Iso.hom_inv_id_assoc,Iso.refl_hom,Category.comp_id]) (by simp [D])

theorem marked_square : IsPullback B.point B.x B.previous
    (B.A.family.prestable.marks 0 ≫ (drop hr B.A).c) := by
  let D := drop hr B.A
  have hs : B.A.family.prestable.marks 0 ≫ D.c ≫ D.old.prestable.projection = 𝟙 _ := by
    rw [D.over_base, B.A.family.prestable.section_eq]
  have he : B.point ≫ B.previous = B.x ≫ B.A.family.prestable.marks 0 ≫ D.c := by
    rw [point,Category.assoc,B.square.w,← Category.assoc]
    exact (congrArg (· ≫ D.c) (cartesianMarks_fst _ _ _ B.A.family.prestable.section_eq 0)).trans
      (Category.assoc _ _ _)
  have hm : IsPullback B.previous F.prestable.projection D.old.prestable.projection B.x := by
    apply (IsPullback.of_hasPullback D.old.prestable.projection B.x).of_iso
      B.toOld.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · rw [previous,Iso.hom_inv_id_assoc,Iso.refl_hom,Category.comp_id]
    · rw [B.toOld.hom_over,Iso.refl_hom,Category.comp_id]
      rfl
    · simp
    simp
  apply IsPullback.of_right _ he hm.flip
  rw [B.section_eq, Category.assoc, hs]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem away : Away B.contract B.point :=
  Away.pull (system_away g n g n hr B.A) B.square B.marked_square

theorem point_line : PointOrLine B.contract (B.source.prestable.marks 0) := by
  apply change_point B.square
  have hm : B.source.prestable.marks 0 ≫ B.origin = B.x ≫ B.A.family.prestable.marks 0 :=
    cartesianMarks_fst _ _ _ B.A.family.prestable.section_eq _
  rw [hm]
  exact system_pointOrLine g n g n hr B.A B.x

instance onto : Surjective B.contract := MorphismProperty.of_isPullback B.square.flip
  (drop hr B.A).onto

instance proper : IsProper B.contract := by
  let _ := F.prestable.proper
  let _ : IsProper (B.contract ≫ F.prestable.projection) := by
    rw [B.over_base]
    exact B.source.prestable.proper
  exact IsProper.of_comp _ F.prestable.projection

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
