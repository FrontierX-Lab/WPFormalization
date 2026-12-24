import Papers.WP.Proof.AlgebraicGeometry.ActualConstantMarkedAutomorphismScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalAffineDualNumberAutomorphism

/-! The literal constant family and the original dual-number family have the same rigidity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev a := Spec.algebraMap K K[ε]
private abbrev p := TrivSqZeroExt.fstHom K K K
private abbrev Y := pullback (a (K := K)) q
private abbrev Y' := pullback q (a (K := K))

private abbrev E : Y q ≅ Y' q := pullbackSymmetry a q

theorem actualConstantDualNumber_closedFibre :
    actualConstantSchemeFieldTest q (p (K := K)) ≫ (E q).hom =
      actualDualNumberClosedFibre q := by
  apply pullback.hom_ext
  · simp only [Category.assoc, E, pullbackSymmetry_hom_comp_fst,
      actualConstantSchemeFieldTest, actualDualNumberClosedFibre, pullback.lift_snd,
      pullback.lift_fst]
  · simp only [Category.assoc, E, pullbackSymmetry_hom_comp_snd,
      actualConstantSchemeFieldTest, actualDualNumberClosedFibre, pullback.lift_fst,
      pullback.lift_snd]

theorem actualConstantDualNumber_markedSection (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) :
    actualConstantSchemeSection (D := K[ε]) s hs ≫ (E q).hom =
      actualDualNumberMarkedSection q s hs := by
  apply pullback.hom_ext
  · simp only [Category.assoc, E, pullbackSymmetry_hom_comp_fst,
      actualConstantSchemeSection_snd, actualDualNumberMarkedSection, pullback.lift_fst]
  · simp only [Category.assoc, E, pullbackSymmetry_hom_comp_snd,
      actualConstantSchemeSection_fst, actualDualNumberMarkedSection, pullback.lift_snd]

/-- The original marked rigidity theorem applies on the literal Cartesian model
used by the universal gauge parameter scheme. -/
theorem actualConstantDualNumber_hom_eq_id_of_original {ι : Type}
    (s : ι → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ i, s i ≫ q = 𝟙 _)
    (hRigidity : ∀ b : Y' q ≅ Y' q,
      b.hom ≫ pullback.snd q a = pullback.snd q a →
      actualDualNumberClosedFibre q ≫ b.hom = actualDualNumberClosedFibre q →
      (∀ i, actualDualNumberMarkedSection q (s i) (hs i) ≫ b.hom =
        actualDualNumberMarkedSection q (s i) (hs i)) → b.hom = 𝟙 _) :
    ∀ b : Y q ≅ Y q, b.hom ≫ pullback.fst a q = pullback.fst a q →
      actualConstantSchemeFieldTest q (p (K := K)) ≫ b.hom =
        actualConstantSchemeFieldTest q (p (K := K)) →
      (∀ i, actualConstantSchemeSection (D := K[ε]) (s i) (hs i) ≫ b.hom =
        actualConstantSchemeSection (D := K[ε]) (s i) (hs i)) → b.hom = 𝟙 _ := by
  intro b hGround hClosed hMarks
  let e := E q
  let v := e.symm ≪≫ b ≪≫ e
  have h₁ : e.hom ≫ v.hom = b.hom ≫ e.hom := by
    change e.hom ≫ e.inv ≫ b.hom ≫ e.hom = _
    rw [Iso.hom_inv_id_assoc]
  have hGround' : v.hom ≫ pullback.snd q a = pullback.snd q a := by
    apply (cancel_epi e.hom).mp
    have h₂ : e.hom ≫ pullback.snd q a = pullback.fst a q :=
      pullbackSymmetry_hom_comp_snd _ _
    calc
      e.hom ≫ v.hom ≫ pullback.snd q a = b.hom ≫ e.hom ≫ pullback.snd q a := by
        rw [← Category.assoc, h₁, Category.assoc]
      _ = e.hom ≫ pullback.snd q a := by rw [h₂, hGround]
  have hClosed' : actualDualNumberClosedFibre q ≫ v.hom = actualDualNumberClosedFibre q := by
    rw [← actualConstantDualNumber_closedFibre q, Category.assoc, h₁,
      ← Category.assoc, hClosed]
  have hMarks' (i : ι) :
      actualDualNumberMarkedSection q (s i) (hs i) ≫ v.hom =
        actualDualNumberMarkedSection q (s i) (hs i) := by
    rw [← actualConstantDualNumber_markedSection q (s i) (hs i), Category.assoc, h₁,
      ← Category.assoc, hMarks]
  have hv := hRigidity v hGround' hClosed' hMarks'
  apply (cancel_mono e.hom).mp
  rw [Category.id_comp, ← h₁, hv, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
