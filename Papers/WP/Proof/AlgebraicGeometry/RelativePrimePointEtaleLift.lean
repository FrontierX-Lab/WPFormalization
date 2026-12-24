import Papers.WP.Proof.AlgebraicGeometry.RelativeFiniteSeparableFieldChartLift
import Papers.WP.Proof.AlgebraicGeometry.RelativeResiduePrincipalLifts

/-! An actual affine étale neighborhood carrying a prescribed finite separable residue extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry

private theorem pair_ext {A : Type*} [CommRing A] {P Q : StandardEtalePair A}
    (hf : P.f = Q.f) (hg : P.g = Q.g) : P = Q := by
  cases P
  cases Q
  cases hf
  cases hg
  rfl

private def pairPresentation {A : Type*} [CommRing A] (Q : StandardEtalePair A) : StandardEtalePresentation A Q.Ring :=
  ⟨Q, Q.X, Q.hasMap_X, by simpa only [Q.lift_X_left, AlgHom.coe_id] using Function.bijective_id⟩

private theorem standardEtaleBaseChangeSpec {A K L : Type w} [CommRing A] [CommRing K] [CommRing L]
    [Algebra A K] [Algebra K L] (Q : StandardEtalePair A) (e : K ⊗[A] Q.Ring ≃ₐ[K] L) :
    ∃ i : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Q.Ring),
      IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (Spec.map (CommRingCat.ofHom (algebraMap A Q.Ring))) (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  let eRing : CommRingCat.of Q.Ring ⟶ CommRingCat.of L :=
    CommRingCat.ofHom (e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := A) (A := K)).toRingHom)
  refine ⟨Spec.map eRing, isPullback_SpecMap_of_isPushout _ _ _ _ ?_⟩
  refine (CommRingCat.isPushout_tensorProduct A K Q.Ring).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
    rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change e (s ⊗ₜ[A] (1 : Q.Ring)) = algebraMap K L s
    exact e.commutes s

variable {R : Type w} [CommRing R] (I : Ideal R) [I.IsPrime]
  (L : Type w) [Field L] [Algebra I.ResidueField L] [FiniteDimensional I.ResidueField L]
  [Algebra.IsSeparable I.ResidueField L]

private abbrev primeResidueMap := Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))
private abbrev liftMap (r : I.primeCompl) (Q : StandardEtalePair (Localization.Away r.val)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r.val) Q.Ring)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r.val)))

/-- A finite separable extension of the actual residue field at any affine prime is the Cartesian field fibre of an étale chart. -/
theorem finiteSeparablePrimeFieldPointEtaleLift :
    ∃ (r : I.primeCompl) (Q : StandardEtalePair (Localization.Away r.val))
      (i : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Q.Ring)),
      Etale (liftMap I r Q) ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap I.ResidueField L))) (liftMap I r Q) (primeResidueMap I) := by
  let P := finiteSeparableStandardEtalePresentation I.ResidueField L
  obtain ⟨r, h⟩ := primeResidue_polynomial_lifts I P.f
  obtain ⟨F, hMap, _, hMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h P.monic_f
  let A := Localization.Away r.val
  let : Algebra A I.ResidueField := (principalToPrimeResidue I r).toAlgebra
  let Q : StandardEtalePair A := ⟨F, hMonic, derivative F, 1, 0, 1, by simp⟩
  have hPair : Q.map (algebraMap A I.ResidueField) = P.P := by
    apply pair_ext
    · exact hMap
    · change Polynomial.map (principalToPrimeResidue I r) (derivative F) = P.g
      rw [← Polynomial.derivative_map, hMap]
      exact (finiteSeparableStandardEtalePresentation_g I.ResidueField L).symm
  have ePair : (Q.map (algebraMap A I.ResidueField)).Ring ≃ₐ[I.ResidueField] L := by
    rw [hPair]
    exact P.equivRing.symm
  let ε : I.ResidueField ⊗[A] Q.Ring ≃ₐ[I.ResidueField] L :=
    (pairPresentation Q).baseChange.equivRing.trans ePair
  obtain ⟨i, hp⟩ := standardEtaleBaseChangeSpec Q ε
  let e := Spec.map (CommRingCat.ofHom (algebraMap A Q.Ring))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let δ := Spec.map (CommRingCat.ofHom (algebraMap A I.ResidueField))
  let : IsOpenImmersion j := IsOpenImmersion.of_isLocalization r.val
  let : Etale e := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hδ : δ ≫ j = primeResidueMap I := by
    change Spec.map (CommRingCat.ofHom (principalToPrimeResidue I r)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (principalToPrimeResidue_coeff I r)
  have hBot : IsPullback δ (𝟙 _) j (primeResidueMap I) :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (g := j) ⟨by rw [Category.id_comp, hδ]⟩).flip
  exact ⟨r, Q, i, inferInstanceAs (Etale (e ≫ j)), by simpa only [Category.comp_id] using hp.paste_vert hBot⟩

/-- The resulting actual étale chart contains a point above the original prime with the prescribed residue field. -/
theorem finiteSeparablePrimePointResidueLift :
    ∃ (r : I.primeCompl) (Q : StandardEtalePair (Localization.Away r.val)) (x : Spec (CommRingCat.of Q.Ring)),
      Etale (liftMap I r Q) ∧ (liftMap I r Q) x = ⟨I, inferInstance⟩ ∧
      Nonempty ((Spec (CommRingCat.of Q.Ring)).residueField x ≃+* L) := by
  obtain ⟨r, Q, i, hEt, hp⟩ := finiteSeparablePrimeFieldPointEtaleLift I L
  let t : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  have hv : SurjectiveOnStalks (primeResidueMap I) :=
    (HasRingHomProperty.Spec_iff (P := @SurjectiveOnStalks)).mpr I.surjectiveOnStalks_residueField
  let : SurjectiveOnStalks i := MorphismProperty.of_isPullback hp.flip hv
  let eL : (Spec (CommRingCat.of L)).residueField t ≃+* L :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of L) t).commRingCatIsoToRingEquiv.trans
      t.asIdeal.algEquivResidueFieldOfField.symm.toRingEquiv
  refine ⟨r, Q, i t, hEt, ?_, ⟨(residueEquivOfSurjectiveOnStalks i t).trans eL⟩⟩
  have he := congrArg (fun g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) => g t) hp.w
  simp only [Scheme.Hom.comp_apply, Spec.map_apply, CommRingCat.hom_ofHom, t, IsLocalRing.comap_closedPoint] at he
  refine he.trans ?_
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R I.ResidueField) (IsLocalRing.maximalIdeal I.ResidueField) = I
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

end WP.AlgebraicGeometry
