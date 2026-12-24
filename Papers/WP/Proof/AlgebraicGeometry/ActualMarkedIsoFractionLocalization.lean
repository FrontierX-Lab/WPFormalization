import Papers.WP.Proof.AlgebraicGeometry.ActualFractionFieldAffineLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoAffineTransitionDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! A literal ordered marked isomorphism over the generic point of an
affine integral scheme extends over an actual principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U X Y : Scheme.{0}} {n : ℕ}

private theorem actualScalarSection_symmetry (f : T ⟶ S) (p : X ⟶ S)
    (a : Fin n → (S ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _) (i : Fin n) :
    actualScalarSection f p (a i) (ha i) ≫ (pullbackSymmetry f p).hom =
      cartesianMarks p f a ha i := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      actualScalarSection_fst, actualScalarSection_snd, cartesianMarks_fst, cartesianMarks_snd]

/-- The given literal ordered marked comparison is preserved along a
further actual scalar map and identifies the composite pullbacks. -/
def actualMarkedIso_over_composite (s : T ⟶ S) (u : U ⟶ T) (p : X ⟶ S) (r : Y ⟶ S)
    (a : Fin n → (S ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _)
    (b : Fin n → (S ⟶ Y)) (hb : ∀ i, b i ≫ r = 𝟙 _)
    (e : MarkedFamilyIso (pullback.snd p s) (pullback.snd r s)
      (cartesianMarks p s a ha) (cartesianMarks r s b hb)) :
    MarkedFamilyIso (pullback.snd p (u ≫ s)) (pullback.snd r (u ≫ s))
      (cartesianMarks p (u ≫ s) a ha) (cartesianMarks r (u ≫ s) b hb) :=
  ((iteratedCartesianMarkedIso p s u a ha).symm.trans
    (e.cartesian u (cartesianMarks_snd p s a ha) (cartesianMarks_snd r s b hb))).trans
      (iteratedCartesianMarkedIso r s u b hb)

variable (A L : Type) [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]

/-- On the original fraction-field model, an ordered marked isomorphism
spreads to some actual nonempty principal open of the domain. -/
theorem exists_actualMarkedIso_over_fractionLocalization
    (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r]
    (a : Fin n → (Spec (CommRingCat.of A) ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _)
    (b : Fin n → (Spec (CommRingCat.of A) ⟶ Y)) (hb : ∀ i, b i ≫ r = 𝟙 _)
    (e : MarkedFamilyIso (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap A L))))
      (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap A L))))
      (cartesianMarks p (Spec.map (CommRingCat.ofHom (algebraMap A L))) a ha)
      (cartesianMarks r (Spec.map (CommRingCat.ofHom (algebraMap A L))) b hb)) :
    ∃ i : (FractionLocalizationIndex A)ᵒᵖ, let s := (actualFractionLocalizationSchemeBase A).app i
      Nonempty (MarkedFamilyIso (pullback.snd p s) (pullback.snd r s)
        (cartesianMarks p s a ha) (cartesianMarks r s b hb)) := by
  let D := (actualFractionLocalizationRingDiagram A).op ⋙ Scheme.Spec
  let t := actualFractionLocalizationSchemeBase A
  let c := actualFractionLocalizationSchemeCone A L
  let q := Spec.map (CommRingCat.ofHom (algebraMap A L))
  have hc : IsLimit c := actualFractionLocalizationSchemeCone_isLimit A L
  have hq : ∀ i, c.π.app i ≫ t.app i = q := actualFractionLocalizationSchemeCone_base A L
  have _ {i j : (FractionLocalizationIndex A)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := by
    change IsAffineHom (Spec.map ((actualFractionLocalizationRingDiagram A).map v.unop))
    infer_instance
  have _ (i : (FractionLocalizationIndex A)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (FractionLocalizationStage A i.unop)))
    infer_instance
  let E := (pullbackSymmetry q p) ≪≫ e.iso ≪≫ (pullbackSymmetry q r).symm
  have hE : E.hom ≫ pullback.fst q r = pullback.fst q p := by
    have hOver : e.iso.hom ≫ pullback.snd r q = pullback.snd p q := e.hom_over
    change (pullbackSymmetry q p).hom ≫ e.iso.hom ≫ (pullbackSymmetry q r).inv ≫
      pullback.fst q r = _
    rw [pullbackSymmetry_inv_comp_fst, hOver, pullbackSymmetry_hom_comp_snd]
  have hm (j : Fin n) : actualScalarSection q p (a j) (ha j) ≫ E.hom =
      actualScalarSection q r (b j) (hb j) := by
    change actualScalarSection q p (a j) (ha j) ≫
      (pullbackSymmetry q p).hom ≫ e.iso.hom ≫ (pullbackSymmetry q r).inv = _
    rw [← Category.assoc, actualScalarSection_symmetry, ← Category.assoc, e.marks,
      ← actualScalarSection_symmetry q r b hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨i, f, hf, hMarks⟩ := exists_actualMarkedIso_at_affineTransitionStage D t p r c q hq hc
    a ha b hb E hE hm
  let s := t.app i
  let F := (pullbackSymmetry s p).symm ≪≫ f ≪≫ pullbackSymmetry s r
  refine ⟨i, ⟨F, ?_, fun j ↦ ?_⟩⟩
  · have hf' : f.hom ≫ pullback.fst s r = pullback.fst s p := hf
    change (pullbackSymmetry s p).inv ≫ f.hom ≫ (pullbackSymmetry s r).hom ≫
      pullback.snd r s = pullback.snd p s
    rw [pullbackSymmetry_hom_comp_snd, hf', pullbackSymmetry_inv_comp_fst]
  · rw [← actualScalarSection_symmetry s p a ha]
    change (actualScalarSection s p (a j) (ha j) ≫ (pullbackSymmetry s p).hom) ≫
      (pullbackSymmetry s p).inv ≫ f.hom ≫ (pullbackSymmetry s r).hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hMarks,
      actualScalarSection_symmetry]

end WP.AlgebraicGeometry.MarkedCurves
