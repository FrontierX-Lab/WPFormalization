import Papers.WP.Proof.AlgebraicGeometry.ActualClosedPointCompletionEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletionNaturality
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.RingHom.Etale

/-! A comparison of the original affine adic completions at the same rational point
gives an original étale principal neighborhood of that point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (a : R →ₐ[K] S) (ρ : S →ₐ[K] K)

private abbrev p := RingHom.ker (ρ.comp a).toRingHom
private abbrev q := RingHom.ker ρ.toRingHom

private theorem rationalKer_isMaximal {T : Type} [CommRing T] [Algebra K T] (f : T →ₐ[K] K) :
    (RingHom.ker f.toRingHom).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro k
  exact ⟨algebraMap K T k, f.commutes k⟩

private instance : (p a ρ).IsMaximal := rationalKer_isMaximal (ρ.comp a)
private instance : (q ρ).IsMaximal := rationalKer_isMaximal ρ

private theorem rational_residue_surjective :
    Function.Surjective (Ideal.ResidueField.map (p a ρ) (q ρ) a.toRingHom rfl) := by
  intro y
  obtain ⟨x, rfl⟩ := (q ρ).algebraMap_residueField_surjective y
  refine ⟨algebraMap R (p a ρ).ResidueField (algebraMap K R (ρ x)), ?_⟩
  rw [Ideal.ResidueField.map_algebraMap]
  change algebraMap S (q ρ).ResidueField (a (algebraMap K R (ρ x))) =
    algebraMap S (q ρ).ResidueField x
  rw [a.commutes, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  change ρ (algebraMap K S (ρ x) - x) = 0
  rw [map_sub, ρ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 3800000 in
-- Localize the literal rational augmentation and use its actual residue-field map.
/-- The original affine algebra map is étale in a principal open containing the given rational
point if its actual adic completion map at that point is a bijection. -/
theorem actualRationalCompletion_exists_etaleAway [IsNoetherianRing R] [Algebra.FiniteType K S]
    (h : Function.Bijective (adicCompletionMap_of_map_le a.toRingHom (p a ρ) (q ρ)
      (Ideal.map_le_iff_le_comap.mpr (show p a ρ ≤ (q ρ).comap a.toRingHom from le_rfl)))) :
    ∃ s : S, ρ s ≠ 0 ∧ ((algebraMap S (Localization.Away s)).comp a.toRingHom).Etale := by
  let _ : Algebra R S := a.toRingHom.toAlgebra
  let _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (a.commutes k).symm
  let _ : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType K R S
  let _ : (q ρ).LiesOver (p a ρ) := ⟨rfl⟩
  let _ : Algebra (Localization.AtPrime (p a ρ)) (Localization.AtPrime (q ρ)) :=
    Localization.AtPrime.algebraOfLiesOver (p a ρ) (q ρ)
  let _ : Algebra.IsSeparable (p a ρ).ResidueField (q ρ).ResidueField :=
    ⟨fun y => by
      obtain ⟨x, rfl⟩ := rational_residue_surjective a ρ y
      exact isSeparable_algebraMap x⟩
  have hLoc := (actualAdicLocalizationCompletion_bijective_iff a.toRingHom (p a ρ) (q ρ) rfl).mp h
  obtain ⟨s, hs, hEtale⟩ := actualLocalCompletion_exists_etaleAway (p a ρ) (q ρ) hLoc
  refine ⟨s, hs, ?_⟩
  change (algebraMap R (Localization.Away s)).Etale
  exact RingHom.etale_algebraMap.mpr hEtale

end WP.AlgebraicGeometry
