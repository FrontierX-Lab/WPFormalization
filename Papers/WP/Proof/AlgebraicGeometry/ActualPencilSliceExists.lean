import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAffine

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


theorem Adjustment.of_iso {P Q Y Z : Scheme.{0}} {l m : P ⟶ Y} {e : Y ⟶ P} {k : Z ⟶ Y}
    (j : P ≅ Q) (h : Adjustment (j.inv ≫ l) (j.inv ≫ m) (e ≫ j.hom) k) :
    Adjustment l m e k := by
  intro A _ I hI s z hz
  obtain ⟨u, ⟨hu, hu', t, ht⟩, huniq⟩ := h I hI s z hz
  refine ⟨u ≫ j.inv, ⟨(Category.assoc _ _ _).trans hu, ?_, t, ht.trans (Category.assoc _ _ _).symm⟩,
    ?_⟩
  · rw [← Category.assoc, hu', Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rintro w ⟨hw, hw', y, hy⟩
  apply (cancel_mono j.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply huniq
  refine ⟨by rw [Category.assoc, Iso.hom_inv_id_assoc, hw], ?_, y, ?_⟩
  · rw [← Category.assoc, hw', Category.assoc, Category.assoc]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact hy

local notation "C" => Spec (CommRingCat.of ℂ)

theorem adjustment_spec {R S : CommRingCat.{0}} (q : Spec R ⟶ C)
    [LocallyOfFiniteType q] (j : Spec S ⟶ pullback q q)
    [LocallyOfFiniteType j] [FormallyUnramified j]
    (e : Spec R ⟶ Spec S) (hl : e ≫ j ≫ pullback.fst q q = 𝟙 _)
    (hm : e ≫ j ≫ pullback.snd q q = 𝟙 _)
    (h : Condition (j ≫ pullback.fst q q) q) (w : C ⟶ Spec R) (hw : w ≫ q = 𝟙 _) :
    ∃ (Z : Scheme.{0}) (k : Z ⟶ Spec R),
      LocallyOfFiniteType k ∧ Mono k ∧ (∃ t, t ≫ k = w) ∧
      Adjustment (j ≫ pullback.fst q q) (j ≫ pullback.snd q q) e k := by
  obtain ⟨c, rfl⟩ := Spec.map_surjective q
  obtain ⟨d, rfl⟩ := Spec.map_surjective e
  obtain ⟨p, rfl⟩ := Spec.map_surjective w
  let a := (Spec.preimage (j ≫ pullback.fst (Spec.map c) (Spec.map c))).hom
  let b := (Spec.preimage (j ≫ pullback.snd (Spec.map c) (Spec.map c))).hom
  have ha : sp a = j ≫ pullback.fst (Spec.map c) (Spec.map c) := Spec.map_preimage _
  have hb : sp b = j ≫ pullback.snd (Spec.map c) (Spec.map c) := Spec.map_preimage _
  let : LocallyOfFiniteType (sp a) := by rw [ha]; infer_instance
  rw [← ha, ← hb]
  apply adjustment_affine a b d.hom _ _ c.hom p.hom _ j ha.symm hb.symm
  · rwa [ha]
  · apply sp_inj
    rw [sp_comp, ha]
    exact hl.trans (Spec.map_id _).symm
  · apply sp_inj
    rw [sp_comp, hb]
    exact hm.trans (Spec.map_id _).symm
  apply sp_inj
  rw [sp_comp]
  exact hw.trans (Spec.map_id _).symm

theorem adjustment_exists {R : CommRingCat.{0}} {P : Scheme.{0}} [IsAffine P]
    (q : Spec R ⟶ C) [LocallyOfFiniteType q] (j : P ⟶ pullback q q)
    [LocallyOfFiniteType j] [FormallyUnramified j]
    (e : Spec R ⟶ P) (hl : e ≫ j ≫ pullback.fst q q = 𝟙 _)
    (hm : e ≫ j ≫ pullback.snd q q = 𝟙 _)
    (h : Condition (j ≫ pullback.fst q q) q) (w : C ⟶ Spec R) (hw : w ≫ q = 𝟙 _) :
    ∃ (Z : Scheme.{0}) (k : Z ⟶ Spec R),
      LocallyOfFiniteType k ∧ Mono k ∧ (∃ t, t ≫ k = w) ∧
      Adjustment (j ≫ pullback.fst q q) (j ≫ pullback.snd q q) e k := by
  let i := P.isoSpec
  let : FormallyUnramified (i.inv ≫ j) :=
    (MorphismProperty.cancel_left_of_respectsIso @FormallyUnramified i.inv j).mpr inferInstance
  obtain ⟨Z, k, hf, hM, ht, hA⟩ := adjustment_spec q (i.inv ≫ j) (e ≫ i.hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, hl])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, hm])
    (by rw [Category.assoc]; exact h.source _) w hw
  simp only [Category.assoc] at hA
  exact ⟨Z, k, hf, hM, ht, Adjustment.of_iso i hA⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
