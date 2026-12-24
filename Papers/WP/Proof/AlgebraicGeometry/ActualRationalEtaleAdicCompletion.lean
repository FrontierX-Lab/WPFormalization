import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionMapComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionOfQuotientIsos
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletionNaturality
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeRationalPointResidue

/-! An actual étale refinement with a rational lift identifies the adic completions
at the actual two affine branch residue ideals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion AlgebraicGeometry CategoryTheory IsLocalRing

namespace WP.AlgebraicGeometry

private abbrev localCompletionMap {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :=
  adicCompletionMap_of_map_le f (maximalIdeal A) (maximalIdeal B) (map_maximalIdeal_le f)

private theorem ringEquiv_toRingHom_isLocalHom {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsLocalHom e.toRingHom := by
  refine ⟨fun x hx => ?_⟩
  change IsUnit (e x) at hx
  have h : IsUnit (e.symm (e x)) := hx.map e.symm
  exact e.symm_apply_apply x ▸ h

private theorem adicMap_congr {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f g : A →+* B) (he : f = g)
    (hf : I.map f ≤ J) (hg : I.map g ≤ J) :
    adicCompletionMap_of_map_le f I J hf = adicCompletionMap_of_map_le g I J hg := by
  subst g
  rfl

private theorem localCompletionMap_bijective_of_bijective {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hf : Function.Bijective f) : Function.Bijective (localCompletionMap f) := by
  apply actualAdicCompletionMap_bijective_of_quotients _ _ _ _ hf.2
  intro n
  rw [← map_maximalIdeal_of_surjective f hf.2, ← Ideal.map_pow, Ideal.comap_map_of_bijective _ hf]

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (ρ : S →ₐ[K] K)

private abbrev p := RingHom.ker (ρ.comp f).toRingHom
private abbrev q := RingHom.ker ρ.toRingHom
private abbrev φ := CommRingCat.ofHom f.toRingHom
private abbrev z : Spec (CommRingCat.of S) := ⟨q ρ, RingHom.ker_isPrime _⟩
private abbrev a := Spec.map (φ f)

private theorem rationalKer_isMaximal {T : Type} [CommRing T] [Algebra K T] (f : T →ₐ[K] K) :
    (RingHom.ker f.toRingHom).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro k
  exact ⟨algebraMap K T k, f.commutes k⟩

private instance : (p f ρ).IsMaximal := rationalKer_isMaximal (ρ.comp f)
private instance : (q ρ).IsMaximal := rationalKer_isMaximal ρ

private theorem prime_comap : p f ρ = (q ρ).comap f.toRingHom := rfl

private theorem actual_residue_surjective :
    Function.Surjective (ResidueField.map ((a f).stalkMap (z ρ)).hom) := by
  let point := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  let ground := Spec.map (CommRingCat.ofHom (algebraMap K R))
  have hPoint : point (closedPoint K) = z ρ := by
    apply PrimeSpectrum.ext
    change (maximalIdeal K).comap ρ.toRingHom = RingHom.ker ρ.toRingHom
    rw [maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
  have hGround : point ≫ (a f ≫ ground) = 𝟙 _ := by
    rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((ρ.comp f).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun k => (ρ.comp f).commutes k
  rw [← hPoint]
  exact rationalPoint_residueMap_surjective (a f) ground point hGround

set_option maxHeartbeats 3100000 in
-- The same rational branch maps induce the localized map and the scheme stalk map.
private theorem actual_affine_localCompletion_bijective [IsNoetherianRing R]
    [Etale (a f)] : Function.Bijective (actualLocalizedAdicComparison f.toRingHom (p f ρ) (q ρ)
      (prime_comap f ρ)) := by
  let z := z ρ
  let p := p f ρ
  let q := q ρ
  let e₀ := (Spec.stalkIso (CommRingCat.of R) ((a f) z)).commRingCatIsoToRingEquiv
  let e₁ := (Spec.stalkIso (CommRingCat.of S) z).commRingCatIsoToRingEquiv
  let g := Localization.localRingHom p q f.toRingHom (prime_comap f ρ)
  let h := ((a f).stalkMap z).hom
  let _ : IsLocalHom e₀.toRingHom := ringEquiv_toRingHom_isLocalHom e₀
  let _ : IsLocalHom e₁.symm.toRingHom := ringEquiv_toRingHom_isLocalHom e₁.symm
  let _ : IsLocalHom g := Localization.isLocalHom_localRingHom p q f.toRingHom (prime_comap f ρ)
  let _ : IsNoetherianRing ((Spec (CommRingCat.of R)).presheaf.stalk ((a f) z)) :=
    isNoetherianRing_of_ringEquiv (Localization.AtPrime p) e₀.symm
  have he : e₁.symm.toRingHom.comp (g.comp e₀.toRingHom) = h := by
    ext x : 1
    exact Scheme.localRingHom_comp_stalkIso_apply (φ f) z x
  have hComp : (localCompletionMap e₁.symm.toRingHom).comp
      ((localCompletionMap g).comp (localCompletionMap e₀.toRingHom)) = localCompletionMap h := by
    have h₀ : (maximalIdeal _).map (g.comp e₀.toRingHom) ≤ maximalIdeal _ := by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (map_maximalIdeal_le e₀.toRingHom)).trans (map_maximalIdeal_le g)
    have h₁ : (maximalIdeal _).map (e₁.symm.toRingHom.comp (g.comp e₀.toRingHom)) ≤
        maximalIdeal _ := by
      rw [he]
      exact map_maximalIdeal_le h
    unfold localCompletionMap
    rw [actualAdicCompletionMap_comp _ _ _ _ _ _ _ h₀,
      actualAdicCompletionMap_comp _ _ _ _ _ _ _ h₁]
    exact adicMap_congr _ _ _ _ he _ _
  have hb := (relativeEtaleStalkCompletionEquiv (a f) z (actual_residue_surjective f ρ)).bijective
  change Function.Bijective (localCompletionMap h) at hb
  rw [← hComp] at hb
  have h₀ := localCompletionMap_bijective_of_bijective e₀.toRingHom e₀.bijective
  have h₁ := localCompletionMap_bijective_of_bijective e₁.symm.toRingHom e₁.symm.bijective
  change Function.Bijective (localCompletionMap e₁.symm.toRingHom ∘
    (localCompletionMap g ∘ localCompletionMap e₀.toRingHom)) at hb
  exact (Function.Bijective.of_comp_iff _ h₀).mp ((Function.Bijective.of_comp_iff' h₁ _).mp hb)

/-- The actual étale affine branch map induces the original adic isomorphism at a rational lift. -/
theorem actualRationalEtaleAdicCompletion_bijective [IsNoetherianRing R]
    (h : Etale (Spec.map (φ f))) :
    Function.Bijective (adicCompletionMap_of_map_le f.toRingHom (p f ρ) (q ρ)
      (Ideal.map_le_iff_le_comap.mpr (prime_comap f ρ).le)) := by
  let _ : Etale (a f) := h
  exact (actualAdicLocalizationCompletion_bijective_iff f.toRingHom (p f ρ) (q ρ)
    (prime_comap f ρ)).mpr (actual_affine_localCompletion_bijective f ρ)

end WP.AlgebraicGeometry
