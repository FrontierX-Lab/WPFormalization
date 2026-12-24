import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies
import Papers.WP.Proof.Geometry.ActualGlobalPointedStableBaseChange
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroMarkedSchemeRigidity

/-! The original global four-marked genus-zero family in the same groupoid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.GlobalStability WP.Geometry.GlobalFourMarked
open WP.Geometry.ThreePatchBase WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem subsingleton_of_four_marked_fibre_iso
    (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of L)) (s : Fin 4 → (Spec (CommRingCat.of L) ⟶ X))
    (e : X ≅ GeneralFieldFibre.Fibre K L ρ)
    (he : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ = p) (π : Equiv.Perm (Fin 4))
    (hmark : ∀ i, s i ≫ e.hom = GeneralMarkedFibre.fieldMark K L ρ (π i)) :
    Subsingleton (MarkedFamilyIso p p s s) := by
  let Y := GeneralFieldFibre.Fibre K L ρ
  let q : Y ⟶ Spec (CommRingCat.of L) := GeneralFieldFibre.structureMorphism K L ρ
  let t := GeneralMarkedFibre.fieldMark K L ρ
  have hs (i : Fin 4) : s (π.symm i) ≫ e.hom = t i := by
    simpa only [Equiv.apply_symm_apply] using hmark (π.symm i)
  have hf (a : MarkedFamilyIso p p s s) : a.iso = Iso.refl X := by
    let b : Y ≅ Y := e.symm.trans (a.iso.trans e)
    have hb : b.hom ≫ q = q := by
      have heq : e.hom ≫ q = p := he
      change (e.inv ≫ a.iso.hom ≫ e.hom) ≫ q = q
      rw [Category.assoc, Category.assoc, heq, a.hom_over, ← heq, e.inv_hom_id_assoc]
    have ht (i : Fin 4) : t i ≫ b.hom = t i := by
      change t i ≫ e.inv ≫ a.iso.hom ≫ e.hom = t i
      have hInv : t i ≫ e.inv = s (π.symm i) := by
        rw [← hs i, Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (t i) e.inv, hInv, ← Category.assoc, a.marks, hs]
    have hbId : b = Iso.refl Y := ZeroMarkedRigidity.all_field_four_marks_rigidity K L ρ b hb ht
    apply Iso.ext
    calc
      a.iso.hom = e.hom ≫ b.hom ≫ e.inv := by simp [b]
      _ = (Iso.refl X).hom := by rw [hbId, Iso.refl_hom, Category.id_comp, e.hom_inv_id]; rfl
  constructor
  intro a b
  apply MarkedFamilyIso.ext_iso
  exact (hf a).trans (hf b).symm

theorem globalFourMarked_geometricAutomorphisms_subsingleton
    (K L : Type) [Field K] [Field L] (y : Spec (CommRingCat.of L) ⟶ projectiveLine K) :
    Subsingleton (MarkedFamilyIso (pullback.snd (projection K) y) (pullback.snd (projection K) y)
      (fibreMark K L y) (fibreMark K L y)) :=
  subsingleton_of_four_marked_fibre_iso K L (inducedFieldMap K L y) _ _ (geometricFibreIso K L y)
    (geometricFibreIso_ground K L y) _ (geometricFibreIso_mark K L y)

/-- The same global family and marked sections, now with geometric automorphism finiteness. -/
def globalFourMarkedStableFamily (K : Type) [Field K] :
    StableMarkedCurveFamily (projectiveLine K) 0 4 where
  prestable := globalPrestable K
  stable L _ _ y := by
    change Finite (MarkedFamilyIso (pullback.snd (projection K) y) (pullback.snd (projection K) y)
      (fibreMark K L y) (fibreMark K L y))
    letI := globalFourMarked_geometricAutomorphisms_subsingleton K L y
    infer_instance

theorem changedFourMarked_geometricAutomorphisms_subsingleton
    (K L : Type) [Field K] [Field L] {T : Scheme.{0}} (g : T ⟶ projectiveLine K)
    (z : Spec (CommRingCat.of L) ⟶ T) :
    Subsingleton (MarkedFamilyIso (pullback.snd (changedProjection K g) z)
      (pullback.snd (changedProjection K g) z) (changedFibreMark K L g z) (changedFibreMark K L g z)) :=
  subsingleton_of_four_marked_fibre_iso K L (inducedFieldMap K L (z ≫ g)) _ _
    (changedOriginalIso K L g z) (changedOriginalIso_ground K L g z) _ (changedOriginalIso_mark K L g z)

/-- Base change uses the original Cartesian family with its original four sections. -/
def changedFourMarkedStableFamily (K : Type) [Field K] {T : Scheme.{0}} (g : T ⟶ projectiveLine K) :
    StableMarkedCurveFamily T 0 4 where
  prestable := changedPrestable K g
  stable L _ _ z := by
    change Finite (MarkedFamilyIso (pullback.snd (changedProjection K g) z)
      (pullback.snd (changedProjection K g) z) (changedFibreMark K L g z) (changedFibreMark K L g z))
    letI := changedFourMarked_geometricAutomorphisms_subsingleton K L g z
    infer_instance

end WP.AlgebraicGeometry.MarkedCurves
