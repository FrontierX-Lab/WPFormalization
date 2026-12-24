import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreExists
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProjection

/-! Functoriality of the chosen contraction with respect to geometric identifications on charts. -/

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

abbrev constant (G : StableMarkedCurveFamily k g (n + 1)) : Family g (n + 1) :=
  ⟨k,inferInstance,𝟙 _,G⟩

theorem transport (hr : 2 < 2 * g + n) {G : StableMarkedCurveFamily k g (n + 1)}
    (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)
    (a : G ⟶ cartesianStableFamily A.family x) :
    ∃ u : (drop hr (constant G)).old ⟶ cartesianStableFamily (drop hr A).old x,
      (drop hr (constant G)).c ≫ u.iso.hom =
        a.iso.hom ≫ fibreMap x (drop hr A).c (drop hr A).over_base := by
  let D := drop hr (constant G)
  let E := drop hr A
  let b : constant G ⟶ A := {
    baseMap := x
    totalMap := a.iso.hom ≫ pullback.fst A.family.prestable.projection x
    ground_eq := hx
    square := by
      have h : IsPullback a.iso.hom G.prestable.projection
          (pullback.snd A.family.prestable.projection x) (𝟙 k) :=
        IsPullback.of_horiz_isIso ⟨a.hom_over.trans (Category.comp_id _).symm⟩
      have he := h.paste_horiz (IsPullback.of_hasPullback A.family.prestable.projection x)
      rw [Category.id_comp] at he
      exact he
    marks := by
      intro i
      change G.prestable.marks i ≫ a.iso.hom ≫ _ = _
      rw [← Category.assoc,a.marks]
      exact cartesianMarks_fst _ _ _ A.family.prestable.section_eq _ }
  obtain ⟨w,hw,he⟩ := (stableSystem hr).map b
  let u : D.old ⟶ cartesianStableFamily E.old x := {
    iso := hw.isoPullback
    hom_over := hw.isoPullback_hom_snd
    marks := by
      intro i
      apply pullback.hom_ext
      · rw [Category.assoc,hw.isoPullback_hom_fst]
        exact (compatible_marks b D E he i).trans
          (cartesianMarks_fst _ _ _ E.old.prestable.section_eq i).symm
      rw [Category.assoc,hw.isoPullback_hom_snd]
      exact (D.old.prestable.section_eq i).trans
        ((cartesianStableFamily E.old x).prestable.section_eq i).symm }
  refine ⟨u,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,fibreMap_fst,
      show u.iso.hom ≫ _ = _ from hw.isoPullback_hom_fst,← Category.assoc a.iso.hom]
    exact he
  rw [Category.assoc,Category.assoc,fibreMap_snd,
    show u.iso.hom ≫ _ = _ from hw.isoPullback_hom_snd]
  exact D.over_base.trans a.hom_over.symm

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem reindex (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)
    (a : cartesianStableFamily A.family x ⟶ B.source) :
    ∃ t : cartesianStableFamily (drop hr A).old x ⟶ F,
      (Lift.mk A ‹_› ‹_› x hx t : Lift hr F).point = B.point := by
  let G := cartesianStableFamily A.family x
  obtain ⟨u,hu⟩ := transport hr A x hx (𝟙 G)
  obtain ⟨v,hv⟩ := transport hr B.A B.x B.base a
  let t : cartesianStableFamily (drop hr A).old x ⟶ F := u.symm ≫ v ≫ B.toOld
  refine ⟨t,?_⟩
  apply point_eq (a := a)
  let D := drop hr (constant G)
  let r := fibreMap x (drop hr A).c (drop hr A).over_base
  change D.c ≫ u.iso.hom = 𝟙 _ ≫ r at hu
  rw [Category.id_comp] at hu
  change a.iso.hom ≫ B.c ≫ B.toOld.iso.hom =
    r ≫ u.iso.inv ≫ v.iso.hom ≫ B.toOld.iso.hom
  rw [← Category.assoc,← hv,← hu,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
