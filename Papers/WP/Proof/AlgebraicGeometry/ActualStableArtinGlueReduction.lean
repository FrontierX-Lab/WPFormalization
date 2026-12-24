import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGlueFlat

/-! Smoothness and isomorphism detection on the original overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {Z X Y T S : Scheme.{0}} {A : Type} [CommRing A] {I : Ideal A}
    (hI : I ^ 2 = ⊥)

local notation "j" => sp (Ideal.Quotient.mk I)
local notation "B" => Spec (CommRingCat.of (A ⧸ I))
local notation "D" => Spec (CommRingCat.of A)

include hI in
theorem smooth_lift {a : Z ⟶ X} {q : Z ⟶ B} {p : X ⟶ D}
    [Flat p] [LocallyOfFinitePresentation p] [Smooth q] (ha : IsPullback a q p j) : Smooth p := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro x _
  obtain ⟨v, hv⟩ := field_factor hI ((D).fromSpecResidueField (p x))
  have e := (IsPullback.of_hasPullback q v).paste_horiz ha
  have : Smooth (pullback.snd p (v ≫ j)) := by
    rw [← e.isoPullback_inv_snd]
    infer_instance
  rw [hv] at this
  exact stalk_formallySmooth_of_smooth_residue_fibre p x this

theorem reduced_iso {Z' : Scheme.{0}} {u : T ⟶ S} {a : Z' ⟶ X} {b : Z' ⟶ Y}
    {p : X ⟶ S} {r : Y ⟶ S} {q : Z' ⟶ T}
    (ha : IsPullback a q p u) (hb : IsPullback b q r u)
    (f : X ⟶ Y) (hf : f ≫ r = p) (h : a ≫ f = b) :
    IsIso (actualBaseChangedRelativeMap f r u) := by
  subst p
  let d := actualBaseChangedRelativeMap f r u
  have he : ha.isoPullback.hom ≫ d = hb.isoPullback.hom := by
    apply pullback.hom_ext
    · unfold d
      rw [Category.assoc, actualBaseChangedRelativeMap_fst, ha.isoPullback_hom_fst_assoc, h,
        hb.isoPullback_hom_fst]
    unfold d
    rw [Category.assoc, actualBaseChangedRelativeMap_snd, ha.isoPullback_hom_snd,
      hb.isoPullback_hom_snd]
  change IsIso d
  rw [show d = ha.isoPullback.inv ≫ hb.isoPullback.hom by rw [← he, Iso.inv_hom_id_assoc]]
  infer_instance

include hI in
theorem iso_lift [IsLocalRing A] [IsArtinianRing A] {a : Z ⟶ X} {b : Z ⟶ Y}
    {p : X ⟶ D} {r : Y ⟶ D} {q : Z ⟶ B} [Flat p]
    (ha : IsPullback a q p j) (hb : IsPullback b q r j)
    (f : X ⟶ Y) [IsAffineHom f] (hf : f ≫ r = p) (h : a ≫ f = b) : IsIso f := by
  obtain ⟨v, hv⟩ := field_factor hI (sp (IsLocalRing.residue A))
  let : Flat (f ≫ r) := by rw [hf]; infer_instance
  apply actualAffineHom_isIso_of_nilpotent_closedFibre f r
    ((isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance)
  change IsIso (actualBaseChangedRelativeMap f r (sp (IsLocalRing.residue A)))
  rw [← hv]
  have e := IsPullback.of_hasPullback q v
  exact reduced_iso (e.paste_horiz ha) (e.paste_horiz hb) f hf
    (by rw [Category.assoc, h])

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
