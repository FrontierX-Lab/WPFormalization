import Papers.WP.Proof.Geometry.Node.ProjectiveCoefficientFibreComparison

/-! The same canonical comparison on both actual polynomial infinity charts. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreGlobal
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
  WP.Geometry.GeneralFieldFibre
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L) (b : Bool)

theorem chartMap_infinityCoordinate (i : Fin 3) :
    chartMap K L ρ (activeIndex b) (ProjectiveZeroFiber.familyInfinityCoordinate K b i) =
      ProjectiveZeroFiber.familyInfinityCoordinate L b i := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (quotientMap K L ρ (ProjectiveSmoothing.variableClass K i))
    ⟨quotientMap K L ρ (ProjectiveSmoothing.variableClass K (activeIndex b) ^ 1), _⟩ = _
  simp only [map_pow, quotientMap_variable]
  rfl

theorem infinityMap_polynomial :
    (ProjectiveZeroFiber.familyInfinityEquiv L b).toRingHom.comp (chartMap K L ρ (activeIndex b)) =
      (Polynomial.mapRingHom (coefficientMap K L ρ)).comp
        (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom := by
  let h := ((ProjectiveZeroFiber.familyInfinityEquiv L b).toRingHom.comp
    (chartMap K L ρ (activeIndex b))).comp
      (ProjectiveZeroFiber.familyInfinityEquiv K b).symm.toRingHom
  have hh : h = Polynomial.mapRingHom (coefficientMap K L ρ) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro p
      have hc : (ProjectiveZeroFiber.familyInfinityEquiv K b).symm (C p) =
          ProjectiveZeroFiber.familyChartGround K (activeIndex b) p := by
        apply (ProjectiveZeroFiber.familyInfinityEquiv K b).injective
        rw [RingEquiv.apply_symm_apply, ProjectiveZeroFiber.familyInfinityEquiv_ground]
      change ProjectiveZeroFiber.familyInfinityEquiv L b
        (chartMap K L ρ (activeIndex b)
          ((ProjectiveZeroFiber.familyInfinityEquiv K b).symm (C p))) = _
      rw [hc, chartMap_ground, ProjectiveZeroFiber.familyInfinityEquiv_ground]
      exact (Polynomial.map_C _).symm
    · have hz : (ProjectiveZeroFiber.familyInfinityEquiv K b).symm X =
          ProjectiveZeroFiber.familyInfinityCoordinate K b 2 := by
        apply (ProjectiveZeroFiber.familyInfinityEquiv K b).injective
        rw [RingEquiv.apply_symm_apply, ProjectiveZeroFiber.familyInfinityEquiv_z]
      change ProjectiveZeroFiber.familyInfinityEquiv L b
        (chartMap K L ρ (activeIndex b)
          ((ProjectiveZeroFiber.familyInfinityEquiv K b).symm X)) = _
      rw [hz, chartMap_infinityCoordinate, ProjectiveZeroFiber.familyInfinityEquiv_z]
      exact (Polynomial.map_X _).symm
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun hh (ProjectiveZeroFiber.familyInfinityEquiv K b a)
  simpa only [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] using ha

@[reassoc] theorem totalMap_infinity : ProjectiveZeroFiber.familyInfinityEmbedding L b ≫
    totalMap K L ρ = Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (coefficientMap K L ρ))) ≫
        ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  rw [ProjectiveZeroFiber.familyInfinityEmbedding, Category.assoc, chartMap_square,
    ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((ProjectiveZeroFiber.familyInfinityEquiv L b).toRingHom.comp
      (chartMap K L ρ (activeIndex b)))) ≫ _ = _
  rw [infinityMap_polynomial]
  rw [ProjectiveZeroFiber.familyInfinityEmbedding, ← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem comparison_infinity :
    GeneralFieldFibre.polynomialChart L L (scalarEvaluation K L ρ) b ≫ comparison K L ρ =
      GeneralFieldFibre.polynomialChart K L ρ b := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, comparison_total]
    change GeneralFieldFibre.polynomialChart L L (scalarEvaluation K L ρ) b ≫
      GeneralFieldFibre.toTotal L L (scalarEvaluation K L ρ) ≫ totalMap K L ρ = _
    rw [GeneralFieldFibre.polynomialChart_total_assoc,
      totalMap_infinity, ← Category.assoc, ← Spec.map_comp,
      GeneralFieldFibre.polynomialChart_total]
    congr 2
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro p
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        GeneralFieldFibre.coefficientEvaluation, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact congrArg C (RingHom.congr_fun (evaluation_coefficient K L ρ) p)
    · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        GeneralFieldFibre.coefficientEvaluation, Polynomial.coe_mapRingHom, Polynomial.map_X]
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, comparison_ground]
    exact GeneralFieldFibre.polynomialChart_ground L L (scalarEvaluation K L ρ) b |>.trans
      (GeneralFieldFibre.polynomialChart_ground K L ρ b).symm

theorem comparisonInfinity_isPullback :
    IsPullback (GeneralFieldFibre.polynomialChart L L (scalarEvaluation K L ρ) b)
      (𝟙 (Spec (CommRingCat.of (Polynomial L)))) (comparison K L ρ)
        (GeneralFieldFibre.polynomialChart K L ρ b) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _
    (by rw [comparison_infinity, Category.id_comp])
  rw [GeneralFieldFibre.polynomialChart_range, GeneralFieldFibre.polynomialChart_range]
  exact comparison_preimage K L ρ (activeIndex b)

theorem comparison_restrict_infinity_isIso :
    IsIso (comparison K L ρ ∣_ GeneralFieldFibre.infinityOpen K L ρ b) := by
  have hlocal : IsIso (pullback.snd (comparison K L ρ)
      (GeneralFieldFibre.polynomialChart K L ρ b)) := by
    have h := (comparisonInfinity_isPullback K L ρ b).isoPullback_inv_snd
    have heq : pullback.snd (comparison K L ρ) (GeneralFieldFibre.polynomialChart K L ρ b) =
        (comparisonInfinity_isPullback K L ρ b).isoPullback.inv := by
      rw [← h, Category.comp_id]
    rw [heq]
    infer_instance
  have h : (MorphismProperty.isomorphisms Scheme)
      (comparison K L ρ ∣_ (GeneralFieldFibre.polynomialChart K L ρ b).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange (comparison K L ρ)
        (GeneralFieldFibre.polynomialChart K L ρ b))).mpr hlocal
  rw [GeneralFieldFibre.polynomialChart_range] at h
  exact h

end WP.Geometry.GeneralFibreGlobal
