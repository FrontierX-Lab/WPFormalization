import Papers.WP.Proof.AlgebraicGeometry.ActualSeparatedOrbitQuotientOpen
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Localization.BaseChange

/-! The inverse image of a nonempty principal open cut out using a single free orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.NefFoundations

variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype G]

private theorem rank_at_orbit_localization (d : A)
    (hb : actualOrbitLocalizationHasDegree B G d)
    (hf : IsFinite (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))))
    (he : Etale (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))))
    (x : PrimeSpectrum (Localization.Away d)) :
    (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))).finrank x =
      Fintype.card G := by
  let T := Localization.Away d
  let L := Localization.Away (algebraMap A B d)
  let F : T →+* L := actualOrbitLocalizationMap d
  let _ : Algebra T L := F.toAlgebra
  let q := Spec.map (CommRingCat.ofHom (algebraMap T L))
  let _ : Etale q := he
  have h : Flat q := inferInstance
  let _ : Module.Finite T L :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf)
  let _ : Module.Flat T L := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h)
  let _ : Nontrivial T := ⟨⟨0, 1, by
    intro h01
    apply x.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h01]
    exact x.asIdeal.zero_mem⟩⟩
  obtain ⟨b⟩ := hb
  let _ : Module.Free T L := Module.Free.of_basis b
  change (Spec.map (CommRingCat.ofHom (algebraMap T L))).finrank x = Fintype.card G
  rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)

private theorem principal_cartesian (d : A) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap A B d)))))
      (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away d)))) := by
  let T := Localization.Away d
  let L := Localization.Away (algebraMap A B d)
  let F : T →+* L := actualOrbitLocalizationMap d
  let _ : Algebra T L := F.toAlgebra
  have h : F.comp (algebraMap A T) = (algebraMap B L).comp (algebraMap A B) :=
    IsLocalization.map_comp _
  let _ : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq' h.symm
  let _ : Algebra.IsPushout A B T L := by
    apply (Algebra.isLocalization_iff_isPushout (Submonoid.powers d) T).mp
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A B T L)

/-- One rational point with trivial stabilizer in an invariant chart suffices
to produce a nonempty open on the given target with an actual finite étale
inverse image of group rank. No flatness is imposed elsewhere. -/
theorem exists_actualFreePointOrbitChart
    {K : Type} [Field K] [Infinite K] [Group G] [Algebra K B]
    [MulSemiringAction G B] [SMulCommClass G A B] [SMulCommClass G K B]
    [Algebra.IsInvariant A B G]
    {X Y : Scheme.{0}} (f : X ⟶ Y)
    (u : Spec (CommRingCat.of B) ⟶ X)
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap A B))) f v)
    (hinj : Function.Injective (algebraMap A B)) (ev : B →ₐ[K] K)
    (hfree : ∀ g : G, g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b) :
    ∃ (U P : Scheme.{0}) (j : U ⟶ Y) (w : P ⟶ X) (q : P ⟶ U),
      Nonempty U ∧ IsOpenImmersion j ∧ Set.range j ⊆ Set.range v ∧
        IsPullback w q f j ∧ IsFinite q ∧ Etale q ∧ Surjective q ∧
        ∀ x : U, q.finrank x = Fintype.card G := by
  obtain ⟨d, hd, hf, he, hs, hb⟩ := exists_freeOrbitQuotientOpen hinj ev hfree
  let T := Localization.Away d
  let L := Localization.Away (algebraMap A B d)
  let i := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let k := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let q := Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))
  let ev' : T →+* K := IsLocalization.Away.lift d
    (isUnit_iff_ne_zero.mpr (show (ev.toRingHom.comp (algebraMap A B)) d ≠ 0 from hd))
  let _ : Nontrivial T := ev'.domain_nontrivial
  have hsq : IsPullback k q (Spec.map (CommRingCat.ofHom (algebraMap A B))) i :=
    principal_cartesian d
  refine ⟨_, _, i ≫ v, k ≫ u, q, (inferInstance : Nonempty (PrimeSpectrum T)),
    inferInstance, ?_, hsq.paste_horiz sq, hf, he, hs, rank_at_orbit_localization d hb hf he⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨i z, rfl⟩

end WP.NefFoundations
