import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDomainCoverOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFractionExtensionModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFiniteFieldExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreOriginalRelativeLineMap

/-! Finite projections spread from the actual geometric generic fibre
to a finite cover of a generic open of the original ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private abbrev HasFiniteMapOver {S T X Y : Scheme.{0}}
    (u : T ⟶ S) (p : X ⟶ S) (r : Y ⟶ S) :=
  ∃ a : pullback u p ⟶ pullback u r,
    IsFinite a ∧ a ≫ pullback.fst u r = pullback.fst u p

private theorem finiteMap_pullback {S T X Y : Scheme.{0}}
    (u : T ⟶ S) (p : X ⟶ S) (r : Y ⟶ S)
    (f : X ⟶ Y) (h : f ≫ r = p) [IsFinite f] : HasFiniteMapOver u p r := by
  let a := pullback.lift (pullback.fst u p) (pullback.snd u p ≫ f) (by
    rw [Category.assoc, h, pullback.condition])
  have ha : a ≫ pullback.fst u r = pullback.fst u p := pullback.lift_fst _ _ _
  have hb : a ≫ pullback.snd u r = pullback.snd u p ≫ f := pullback.lift_snd _ _ _
  have P : IsPullback (a ≫ pullback.fst u r) (pullback.snd u p) u (f ≫ r) := by
    rw [ha, h]
    exact IsPullback.of_hasPullback u p
  exact ⟨a, MorphismProperty.of_isPullback (P := @IsFinite)
      (P.of_right hb (IsPullback.of_hasPullback u r)).flip inferInstance, ha⟩

private theorem pullbackOfComposite {S T U X : Scheme.{0}}
    (s : T ⟶ S) (u : U ⟶ T) (p : X ⟶ S) :
    IsPullback (pullback.fst u (pullback.fst s p))
      (pullback.snd u (pullback.fst s p) ≫ pullback.snd s p) (u ≫ s) p :=
  (IsPullback.of_hasPullback u (pullback.fst s p)).paste_vert (IsPullback.of_hasPullback s p)

private theorem finiteMap_over_composite {S T U X Y : Scheme.{0}}
    (s : T ⟶ S) (u : U ⟶ T) (p : X ⟶ S) (r : Y ⟶ S)
    (h : HasFiniteMapOver u (pullback.fst s p) (pullback.fst s r)) :
    HasFiniteMapOver (u ≫ s) p r := by
  obtain ⟨a, hFin, ha⟩ := h
  let : IsFinite a := hFin
  let e := (pullbackOfComposite s u p).isoPullback
  let e' := (pullbackOfComposite s u r).isoPullback
  have hE : e.inv ≫ pullback.fst u (pullback.fst s p) = pullback.fst (u ≫ s) p :=
    (pullbackOfComposite s u p).isoPullback_inv_fst
  have hE' : e'.hom ≫ pullback.fst (u ≫ s) r = pullback.fst u (pullback.fst s r) :=
    (pullbackOfComposite s u r).isoPullback_hom_fst
  refine ⟨e.inv ≫ a ≫ e'.hom, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, hE', ha, hE]

/-- A finite projection between literal pullbacks over a finite surjective
affine cover of an open containing the original generic point. -/
abbrev ActualFiniteMapOverGenericCover {A : Type} [CommRing A] [IsDomain A]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A)) :=
  let g : ↥(Spec (CommRingCat.of A)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
  ∃ U : (Spec (CommRingCat.of A)).Opens, g ∈ U ∧ IsAffine U.toScheme ∧
    ∃ (T : Scheme.{0}) (t : T ⟶ U.toScheme), IsAffine T ∧ IsFinite t ∧ Surjective t ∧
      HasFiniteMapOver (t ≫ U.ι) p r

private theorem finiteMap_over_cover {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hi : Function.Injective (algebraMap A B)) {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    (d : B) (hd : d ≠ 0) (hf : HasFiniteMapOver (scalar B (Localization.Away d))
      (pullback.fst (scalar A B) p) (pullback.fst (scalar A B) r)) :
    ActualFiniteMapOverGenericCover p r := by
  let q := scalar A B
  let s := scalar B (Localization.Away d)
  let : IsFinite q := actualFiniteDomainAlgebra_SpecMap_isFinite A B
  let : Surjective q := actualFiniteDomainAlgebra_SpecMap_surjective A B hi
  let : IsOpenImmersion s :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) d
  let O := actualProperCoverInsideOpen q s
  let g : ↥(Spec (CommRingCat.of A)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
  have hg : g ∈ O := actualFiniteDomainCover_generic_mem_insideAway A B d hd
  obtain ⟨_, ⟨c, rfl⟩, hC, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hg O.isOpen
  let U : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen c
  let : IsAffine U.toScheme := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) c
  obtain ⟨w, hw⟩ := exists_actualProperCoverInsideOpen_factor q s U hSub
  let t := pullback.fst U.ι q
  have h : (w ≫ s) ≫ q = t ≫ U.ι := by
    rw [hw]
    exact pullback.condition.symm
  let pB := pullback.fst q p
  let rB := pullback.fst q r
  obtain ⟨f, hFin, hf'⟩ := hf
  let : IsFinite f := hFin
  have hF := finiteMap_pullback w (pullback.fst s pB) (pullback.fst s rB) f hf'
  have hA := finiteMap_over_composite s w pB rB hF
  have hA' := finiteMap_over_composite q (w ≫ s) p r hA
  refine ⟨U, hC, inferInstance, _, t, isAffine_of_isAffineHom t, inferInstance, inferInstance, ?_⟩
  rw [← h]
  exact hA'

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

private theorem finiteMap_exists_over_original_open_cover [Module.Finite K L]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (h : HasFiniteMapOver (scalar A L) p r) : ActualFiniteMapOverGenericCover p r := by
  obtain ⟨f, hFin, hf⟩ := h
  let : IsFinite f := hFin
  obtain ⟨B, hB, _, i, f', hfin, hf'⟩ :=
    exists_actualFiniteMorphism_over_fractionExtensionModel A K L p r f hf
  let : Module.Finite A B := hB
  have hInj : Function.Injective (algebraMap A B) := by
    intro x y h
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg (algebraMap B L) h
  exact finiteMap_over_cover hInj p r (fractionLocalizationDenominator B i.unop)
    (fractionLocalizationDenominator_ne_zero B i.unop) ⟨f', hfin, hf'⟩

set_option maxHeartbeats 350000 in
-- The scalar comparison is through the two actual field structures.
private theorem finiteMap_exists_over_algebraic_open_cover [Algebra.IsAlgebraic K L]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (h : HasFiniteMapOver (scalar A L) p r) : ActualFiniteMapOverGenericCover p r := by
  obtain ⟨f, hFin, hf⟩ := h
  let : IsFinite f := hFin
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
  obtain ⟨i, hField, hF, a, hFin', ha, _⟩ :=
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
  let : IsFinite a := hFin'
  have ha₀ : a ≫ pullback.fst (scalar K M) rK = pullback.fst (scalar K M) pK := ha
  let a' := P'.inv ≫ a ≫ R'.hom
  let : IsFinite a' := inferInstanceAs (IsFinite (P'.inv ≫ a ≫ R'.hom))
  have ha' : a' ≫ pullback.fst (scalar A M) r = pullback.fst (scalar A M) p := by
    change (P'.inv ≫ a ≫ R'.hom) ≫ pullback.fst (scalar A M) r = _
    rw [Category.assoc, Category.assoc, actualScalarFirstPullbackCompIso_over A K M r]
    change P'.inv ≫ (a ≫ pullback.fst (scalar K M) rK) = _
    rw [ha₀]
    exact hP'
  exact finiteMap_exists_over_original_open_cover A K M p r ⟨a', inferInstance, ha'⟩

/-- If the original family has a prestable geometric generic fibre, it has
an actual finite projection to the original relative line over a finite
surjective cover of an open containing the original generic point. -/
theorem exists_actualPrestableGenericFibre_finiteRelativeLine_openCover
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {X : Scheme.{0}}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] {genus : ℕ}
    (F : PrestableFieldFibre (pullback.fst (scalar A L) p) genus) :
    let r := pullback.snd (lineStructureMorphism ℂ) b
    ActualFiniteMapOverGenericCover p r := by
  let r := pullback.snd (lineStructureMorphism ℂ) b
  let : IsProper (lineStructureMorphism ℂ) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℂ
  let : Smooth (lineStructureMorphism ℂ) := originalProjectiveLine_smooth ℂ
  exact finiteMap_exists_over_algebraic_open_cover A K L p r
    (exists_actualPrestableFibre_finiteOriginalRelativeLineMap b (scalar A L) p F)

end WP.AlgebraicGeometry.MarkedCurves
