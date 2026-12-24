import Papers.WP.Proof.AlgebraicGeometry.ActualFreeAffineInvariantQuotient
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Localization.BaseChange

/-! The intrinsic rank of the finite quotient at every prime of the invariant ring. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

open AlgebraicGeometry

variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype G]

/-- A discriminant open with an orbit basis computes the original morphism's
rank at every point of that open, including its non-closed points. -/
theorem actualOrbitLocalizationHasDegree.finrank [Module.Finite A B] [Module.Flat A B]
    {d : A} (h : actualOrbitLocalizationHasDegree B G d)
    (x : PrimeSpectrum A) (hx : d ∉ x.asIdeal) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).finrank x = Fintype.card G := by
  let p := algebraMap A B d
  let T := Localization.Away d
  let L := Localization.Away p
  let f : T →+* L := actualOrbitLocalizationMap d
  let _ : Algebra T L := f.toAlgebra
  have hCompose : f.comp (algebraMap A T) = (algebraMap B L).comp (algebraMap A B) := by
    apply IsLocalization.map_comp
  let _ : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq' hCompose.symm
  let _ : Algebra.IsPushout A B T L := by
    apply (Algebra.isLocalization_iff_isPushout (Submonoid.powers d) T).mp
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have hx' : x ∈ Set.range (PrimeSpectrum.comap (algebraMap A T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T d]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have h01 : (0 : T) ≠ 1 := by
    intro h01
    apply y.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h01]
    exact y.asIdeal.zero_mem
  let _ : Nontrivial T := ⟨⟨0, 1, h01⟩⟩
  obtain ⟨b⟩ := h
  let _ : Module.Free T L := Module.Free.of_basis b
  rw [Scheme.Hom.finrank_SpecMap_algebraMap, ← Algebra.rankAtStalk_eq_of_isPushout A B T L y,
    Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)

/-- Freeness at rational points already forces the finite étale projection
to have degree the group order at every scheme point. -/
theorem actualFreeAffineQuotient_finrank {K : Type} [Field K] [IsAlgClosed K] [Infinite K]
    [Group G] [Algebra K B] [Algebra.FiniteType K B] [MulSemiringAction G B]
    [SMulCommClass G A B] [SMulCommClass G K B] [Algebra.IsInvariant A B G]
    (hinj : Function.Injective (algebraMap A B))
    (hfree : ∀ (ev : B →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b)
    (x : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).finrank x = Fintype.card G := by
  obtain ⟨hfin, het, _, s, hs, hb⟩ :=
    freeAction_invariantQuotient_finite_etale_surjective hinj hfree
  let q := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let _ : Etale q := het
  have hf : Flat q := inferInstance
  let _ : Module.Finite A B :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfin)
  let _ : Module.Flat A B :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)
  obtain ⟨d, hd, hdx⟩ : ∃ d ∈ s, d ∉ x.asIdeal := by
    by_contra! hc
    exact x.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.mpr hc))
  exact (hb d hd).finrank x hdx

end WP.NefFoundations
