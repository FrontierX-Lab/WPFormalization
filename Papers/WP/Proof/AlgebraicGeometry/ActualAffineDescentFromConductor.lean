import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteModuleFromConductorPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualConductorSectionPushout
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Affineness of the original open is detected by the finite
normalization and the actual conductor square of its functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1050000 in
-- The original affinization is proper and quasi-finite using the genuine finite source map.
/-- A finite original section map from a separated Noetherian scheme
over a field to a surjective affine source makes the original scheme affine. -/
theorem actualAffine_of_surjective_with_finite_originalSections
    {K : Type} [Field K] {X N : Scheme.{0}} [X.IsSeparated] [NoetherianSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : N ⟶ X) [Surjective f] [IsAffine N] (hF : f.appTop.hom.Finite) : IsAffine X := by
  let c := X.toSpecΓ
  let ρ := Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop)
  have hq : c ≫ ρ = q := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop) = _
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let _ : LocallyOfFiniteType (c ≫ ρ) := hq.symm ▸ inferInstanceAs (LocallyOfFiniteType q)
  let _ : LocallyOfFiniteType c := locallyOfFiniteType_of_comp c ρ
  let _ : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff _).mpr hF
  let _ : IsFinite (f ≫ c) := by
    change IsFinite (f ≫ X.toSpecΓ)
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  let _ : UniversallyClosed c := UniversallyClosed.of_comp_surjective f c
  let _ : IsProper c := ⟨⟩
  let _ : LocallyQuasiFinite c := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton c
    intro y
    have hFinite := ((f ≫ c).finite_preimage_singleton y).image f
    refine hFinite.subset ?_
    intro x hx
    obtain ⟨z, rfl⟩ := f.surjective x
    refine ⟨z, ?_, rfl⟩
    simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx
  let _ : IsFinite c := IsFinite.of_isProper_of_locallyQuasiFinite c
  exact isAffine_of_isAffineHom c

/-- The actual conductor section diagram proves affineness of the
original scheme when its normalization and conductor base are affine. -/
theorem actualConductor_isAffine_of_normalizedAffine
    {K : Type} [Field K] {X N D B : Scheme.{0}} [X.IsSeparated] [NoetherianSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : N ⟶ X) (g : D ⟶ X) (a : B ⟶ N) (b : B ⟶ D)
    [Surjective f] [IsAffine N] [IsAffine D] [IsClosedImmersion a] [IsFinite b]
    (h : a ≫ f = b ≫ g) (hS : ActualConductorSectionPullback a b f g h) : IsAffine X := by
  have H : IsPullback f.appTop g.appTop a.appTop b.appTop := by
    have hp := hS ⊤
    change IsPullback f.appTop g.appTop (a.appLE ⊤ ⊤ (by simp)) (b.appLE ⊤ ⊤ (by simp)) at hp
    have ha : a.appLE ⊤ ⊤ (by simp) = a.appTop := a.appLE_eq_app
    have hb : b.appLE ⊤ ⊤ (by simp) = b.appTop := b.appLE_eq_app
    rwa [ha, hb] at hp
  have ha : Function.Surjective a.appTop :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine a).2
  exact actualAffine_of_surjective_with_finite_originalSections q f
    (actualConductorPullback_finite_normalizedRing _ _ _ _ H ha b.finite_appTop)

private theorem appTop_naturalOpen_image {X : Scheme.{0}} (U : X.Opens) : U.ι ''ᵁ ⊤ = U :=
  U.ι.image_top_eq_opensRange.trans U.opensRange_ι

private theorem closedImmersion_app_surjective {X Y : Scheme.{0}} (a : X ⟶ Y)
    [IsClosedImmersion a] (U : Y.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (a.app U) := by
  let _ : IsAffine U.toScheme := hU
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (a ∣_ U)).2
  rw [morphismRestrict_appTop] at h
  let k := X.presheaf.map (eqToHom (image_morphismRestrict_preimage a U ⊤)).op
  have hi := (ConcreteCategory.bijective_of_isIso k).injective
  have hSurj : Function.Surjective (a.app (U.ι ''ᵁ ⊤)) := by
    intro x
    obtain ⟨y, hy⟩ := h (k x)
    exact ⟨y, hi hy⟩
  exact (appTop_naturalOpen_image U) ▸ hSurj

private theorem finite_appTop_morphismRestrict {X Y : Scheme.{0}} (a : X ⟶ Y)
    (U : Y.Opens) (h : (a.app U).hom.Finite) : ((a ∣_ U).appTop).hom.Finite := by
  have hFin : (a.app (U.ι ''ᵁ ⊤)).hom.Finite := (appTop_naturalOpen_image U).symm ▸ h
  rw [morphismRestrict_appTop, CommRingCat.hom_comp]
  let k := X.presheaf.map (eqToHom (image_morphismRestrict_preimage a U ⊤)).op
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso k).surjective) hFin

set_option maxHeartbeats 1300000 in
-- Use the exact square of sections on this original open and its actual pullbacks.
/-- An original open whose actual inverse images in its normalization
and reduced singular locus are affine is itself affine. -/
theorem actualConductor_isAffineOpen_of_affinePreimages
    {K : Type} [Field K] {X N D B : Scheme.{0}} [X.IsSeparated] [NoetherianSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : N ⟶ X) (g : D ⟶ X) (a : B ⟶ N) (b : B ⟶ D)
    [Surjective f] [IsClosedImmersion a] [IsFinite b]
    (h : a ≫ f = b ≫ g) (hS : ActualConductorSectionPullback a b f g h)
    (U : X.Opens) (hN : IsAffineOpen (f ⁻¹ᵁ U)) (hD : IsAffineOpen (g ⁻¹ᵁ U)) :
    IsAffineOpen U := by
  let W := (a ≫ f) ⁻¹ᵁ U
  let α := a.appLE (f ⁻¹ᵁ U) W (by exact le_rfl)
  let β := b.appLE (g ⁻¹ᵁ U) W (by rw [show W = b ⁻¹ᵁ (g ⁻¹ᵁ U) from
    congrArg (fun t : B ⟶ X => t ⁻¹ᵁ U) h])
  have H : IsPullback (f.app U) (g.app U) α β := hS U
  have hαEq : α = a.app (f ⁻¹ᵁ U) := a.appLE_eq_app
  have hα : Function.Surjective α := hαEq.symm ▸ closedImmersion_app_surjective a _ hN
  have hβ : β.hom.Finite := by
    let e : W = b ⁻¹ᵁ (g ⁻¹ᵁ U) := congrArg (fun t : B ⟶ X => t ⁻¹ᵁ U) h
    let k := B.presheaf.map (eqToHom e).op
    change ((b.app (g ⁻¹ᵁ U) ≫ k).hom).Finite
    rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso k).surjective)
      (b.finite_app _ hD)
  let _ : IsAffine (f ⁻¹ᵁ U).toScheme := hN
  let _ : NoetherianSpace ↥U.toScheme := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : U.toScheme.IsSeparated := ⟨by
    rw [← terminal.comp_from U.ι]
    infer_instance⟩
  let _ : Surjective (f ∣_ U) := ⟨by
    intro x
    obtain ⟨y, hy⟩ := f.surjective (U.ι x)
    have hyU : y ∈ f ⁻¹ᵁ U := by
      change f y ∈ U
      rw [hy]
      exact x.property
    refine ⟨⟨y, hyU⟩, ?_⟩
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact hy⟩
  have hFin := actualConductorPullback_finite_normalizedRing _ _ _ _ H hα hβ
  exact actualAffine_of_surjective_with_finite_originalSections (U.ι ≫ q)
    (f ∣_ U) (finite_appTop_morphismRestrict f U hFin)

end WP.AlgebraicGeometry.MarkedCurves
