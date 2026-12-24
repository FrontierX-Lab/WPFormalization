import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFractionExtensionModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFiniteFieldExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreOriginalRelativeLineMap

/-! A finite projection over the actual algebraic generic field descends
to an original principal open in a finite embedded domain over the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- An actual finite projection over an embedded finite domain stage of
the original geometric generic field. -/
abbrev ActualFiniteMapOverEmbeddedDomain {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A)) :=
  ∃ (M : Subalgebra K L), letI : Algebra A M := Algebra.compHom M (algebraMap A K)
    ∃ (B : Subalgebra A M) (d : B), Module.Finite A B ∧ d ≠ 0 ∧
      let T := Localization.Away d
      letI : Algebra A T := Algebra.compHom T (algebraMap A B)
      let u := scalar A T
      ∃ f : pullback u p ⟶ pullback u r, IsFinite f ∧
        f ≫ pullback.fst u r = pullback.fst u p

set_option maxHeartbeats 1300000 in
-- Keep the intermediate fields inside the given algebraic extension and compare all actual pullbacks.
/-- An actual finite morphism of proper schemes over the algebraic generic
field descends to a principal open of an embedded finite domain. -/
theorem exists_actualFiniteMap_over_embeddedDomain [Algebra.IsAlgebraic K L]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (f : pullback (scalar A L) p ⟶ pullback (scalar A L) r) [IsFinite f]
    (hf : f ≫ pullback.fst (scalar A L) r = pullback.fst (scalar A L) p) :
    ActualFiniteMapOverEmbeddedDomain A K L p r := by
  let pK := pullback.fst (scalar A K) p
  let rK := pullback.fst (scalar A K) r
  let P := actualScalarFirstPullbackCompIso A K L p
  let R := actualScalarFirstPullbackCompIso A K L r
  let fK := P.hom ≫ f ≫ R.inv
  have hR : R.inv ≫ pullback.fst (scalar K L) rK = pullback.fst (scalar A L) r := by
    rw [← actualScalarFirstPullbackCompIso_over A K L r]
    exact R.inv_hom_id_assoc _
  have hfK : fK ≫ pullback.fst (scalar K L) rK = pullback.fst (scalar K L) pK := by
    change (P.hom ≫ f ≫ R.inv) ≫ pullback.fst (scalar K L) rK = _
    rw [Category.assoc, Category.assoc, hR, hf]
    exact actualScalarFirstPullbackCompIso_over A K L p
  let : IsFinite fK := inferInstanceAs (IsFinite (P.hom ≫ f ≫ R.inv))
  obtain ⟨i, hField, hF, a, hFin, ha, _⟩ :=
    exists_actualFiniteMorphism_over_finiteFieldExtension K L pK rK fK hfK
  let M := affineFiniteCoefficientAlgebra K L i.unop
  let : Field M := hField.toField
  let : Module.Finite K M := hF
  let : Algebra A M := Algebra.compHom M (algebraMap A K)
  let : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq' rfl
  let P' := actualScalarFirstPullbackCompIso A K M p
  let R' := actualScalarFirstPullbackCompIso A K M r
  have hP' : P'.inv ≫ pullback.fst (scalar K M) pK = pullback.fst (scalar A M) p := by
    rw [← actualScalarFirstPullbackCompIso_over A K M p]
    exact P'.inv_hom_id_assoc _
  let : IsFinite a := hFin
  have ha₀ : a ≫ pullback.fst (scalar K M) rK = pullback.fst (scalar K M) pK := ha
  let a' := P'.inv ≫ a ≫ R'.hom
  have ha' : a' ≫ pullback.fst (scalar A M) r = pullback.fst (scalar A M) p := by
    change (P'.inv ≫ a ≫ R'.hom) ≫ pullback.fst (scalar A M) r = _
    rw [Category.assoc, Category.assoc, actualScalarFirstPullbackCompIso_over A K M r]
    change P'.inv ≫ (a ≫ pullback.fst (scalar K M) rK) = _
    rw [ha₀]
    exact hP'
  let : IsFinite a' := inferInstanceAs (IsFinite (P'.inv ≫ a ≫ R'.hom))
  obtain ⟨B, hB, _, j, b, hFinB, hb⟩ :=
    exists_actualFiniteMorphism_over_fractionExtensionModel A K M p r a' ha'
  let d := fractionLocalizationDenominator B j.unop
  let T := Localization.Away d
  let : Algebra B T := inferInstanceAs (Algebra B (Localization.Away d))
  let : Algebra A T := Algebra.compHom T (algebraMap A B)
  let q := scalar A B
  let s := scalar B T
  have hs : s ≫ q = scalar A T := by
    change Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom (algebraMap A T))
    rw [← Spec.map_comp]
    rfl
  have comparison {Z : Scheme.{0}} (z : Z ⟶ Spec (CommRingCat.of A)) :
      IsPullback (pullback.fst s (pullback.fst q z))
        (pullback.snd s (pullback.fst q z) ≫ pullback.snd q z) (scalar A T) z := by
    rw [← hs]
    exact (IsPullback.of_hasPullback s (pullback.fst q z)).paste_vert
      (IsPullback.of_hasPullback q z)
  let P'' := (comparison p).isoPullback
  let R'' := (comparison r).isoPullback
  let bT : pullback s (pullback.fst q p) ⟶ pullback s (pullback.fst q r) := b
  let : IsFinite bT := hFinB
  have hbT : bT ≫ pullback.fst s (pullback.fst q r) = pullback.fst s (pullback.fst q p) := hb
  let F := P''.inv ≫ bT ≫ R''.hom
  have hP'' : P''.inv ≫ pullback.fst (scalar B T) (pullback.fst (scalar A B) p) =
      pullback.fst (scalar A T) p := by
    exact (comparison p).isoPullback_inv_fst
  have hF : F ≫ pullback.fst (scalar A T) r = pullback.fst (scalar A T) p := by
    change (P''.inv ≫ bT ≫ R''.hom) ≫ pullback.fst (scalar A T) r = _
    rw [Category.assoc, Category.assoc, (comparison r).isoPullback_hom_fst]
    rw [hbT]
    exact hP''
  exact ⟨M, B, d, hB, fractionLocalizationDenominator_ne_zero B j.unop, F,
    inferInstanceAs (IsFinite (P''.inv ≫ bT ≫ R''.hom)), hF⟩

/-- A proper original nodal model with its prestable geometric generic
fibre admits the original relative-line projection on an embedded domain stage. -/
theorem exists_actualPrestableGenericFibre_finiteRelativeLine_embeddedDomain
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {X : Scheme.{0}} {genus : ℕ}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p]
    (F : PrestableFieldFibre (pullback.fst (scalar A L) p) genus) :
    ActualFiniteMapOverEmbeddedDomain A K L p (pullback.snd (lineStructureMorphism ℂ) b) := by
  let r := pullback.snd (lineStructureMorphism ℂ) b
  let : IsProper (lineStructureMorphism ℂ) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℂ
  let : Smooth (lineStructureMorphism ℂ) := originalProjectiveLine_smooth ℂ
  let : IsProper r := inferInstanceAs (IsProper (pullback.snd (lineStructureMorphism ℂ) b))
  let : LocallyOfFinitePresentation r := inferInstanceAs
    (LocallyOfFinitePresentation (pullback.snd (lineStructureMorphism ℂ) b))
  obtain ⟨a, hFin, ha⟩ :=
    exists_actualPrestableFibre_finiteOriginalRelativeLineMap b (scalar A L) p F
  let : IsFinite a := hFin
  exact exists_actualFiniteMap_over_embeddedDomain A K L p r a ha

end WP.AlgebraicGeometry.MarkedCurves
