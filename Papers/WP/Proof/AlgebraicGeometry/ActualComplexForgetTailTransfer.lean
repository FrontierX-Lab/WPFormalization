import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit

/-! Comparison of two presentations by the same components, with the ordered marks fixed. -/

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

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open SepTree.Cutting

variable {F : StableMarkedCurveFamily S g n} {D : StableMarkedCurveFamily S 0 3}
    {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

variable {F' : StableMarkedCurveFamily S g n} {D' : StableMarkedCurveFamily S 0 3}
    {G' : StableMarkedCurveFamily S g (n + 1)}

def Split.transfer (H : Split F t D G) (u : F' ⟶ F) (v : D' ⟶ D) (w : G ⟶ G') :
    Split F' t D' G' where
  i := u.iso.hom ≫ H.i ≫ w.iso.hom
  j := v.iso.hom ≫ H.j ≫ w.iso.hom
  hi := by rw [Category.assoc,Category.assoc,w.hom_over,H.hi,u.hom_over]
  hj := by rw [Category.assoc,Category.assoc,w.hom_over,H.hj,v.hom_over]
  first := by infer_instance
  second := by infer_instance
  meet := by
    apply H.meet.of_iso (Iso.refl _) u.iso.symm v.iso.symm w.iso
    · rw [Iso.refl_hom,Category.id_comp,Iso.symm_hom,
        ← u.marks,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    · rw [Iso.refl_hom,Category.id_comp,Iso.symm_hom,
        ← v.marks,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    · rw [Iso.symm_hom,Iso.inv_hom_id_assoc]
    rw [Iso.symm_hom,Iso.inv_hom_id_assoc]
  cover := by
    change Set.range ((w.iso.hom ∘ H.i) ∘ u.iso.hom) ∪
        Set.range ((w.iso.hom ∘ H.j) ∘ v.iso.hom) = _
    rw [Set.range_comp,Set.range_comp (w.iso.hom ∘ H.j),
      u.iso.hom.surjective.range_eq,v.iso.hom.surjective.range_eq,
      Set.image_univ,Set.image_univ,Set.range_comp,Set.range_comp,← Set.image_union,H.cover,
      Set.image_univ,w.iso.hom.surjective.range_eq]
  fresh := by rw [← w.marks,H.fresh,← Category.assoc (D'.prestable.marks _),v.marks,Category.assoc]
  here := by rw [← w.marks,H.here,← Category.assoc (D'.prestable.marks _),v.marks,Category.assoc]
  away s hs := by
    rw [← w.marks,H.away _ hs,← Category.assoc (F'.prestable.marks _),u.marks,Category.assoc]

theorem Split.iso (H : Split F t D G) (H' : Split F t D G')
    [IsReduced G.prestable.curve] [IsReduced G'.prestable.curve] :
    ∃ a : G ⟶ G', H.i ≫ a.iso.hom = H'.i ∧ H.j ≫ a.iso.hom = H'.j := by
  have h := pushout_of_cover H.meet H.cover
  have h' := pushout_of_cover H'.meet H'.cover
  let _ := h.hasPushout
  let e := h.isoPushout ≪≫ h'.isoPushout.symm
  have hi : H.i ≫ e.hom = H'.i := by simp [e]
  have hj : H.j ≫ e.hom = H'.j := by simp [e]
  refine ⟨⟨e,?_,?_⟩,hi,hj⟩
  · apply h.hom_ext
    · rw [← Category.assoc,hi,H'.hi,H.hi]
    rw [← Category.assoc,hj,H'.hj,H.hj]
  intro s
  induction s using Fin.cases with
  | zero => rw [H.fresh,H'.fresh,Category.assoc,hj]
  | succ s =>
    by_cases he : s = t
    · subst s
      rw [H.here,H'.here,Category.assoc,hj]
    rw [H.away _ he,H'.away _ he,Category.assoc,hi]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
