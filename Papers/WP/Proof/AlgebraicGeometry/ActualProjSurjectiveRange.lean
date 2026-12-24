import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveGradedClosedImmersion

/-! Identify the exact point support of the projective scheme of a graded quotient. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The image of the actual `Proj` of a quotient consists of precisely the
original projective points containing the quotient kernel. -/
theorem actualProjMapOfSurjective_mem_range_iff
    (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) (x : Proj 𝒜) :
    x ∈ Set.range (actualProjMapOfSurjective f hf) ↔
      RingHom.ker f ≤ x.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ a ha
    change f a ∈ y.asHomogeneousIdeal.toIdeal
    rw [RingHom.mem_ker.mp ha]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hx
    let P := x.asHomogeneousIdeal
    let Q := P.map f
    let : P.toIdeal.IsPrime := x.isPrime
    have hKer : RingHom.ker f ≤ P.toIdeal := hx
    have hQ : Q.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hf hKer
    have hCQ : Q.comap f = P := by
      apply HomogeneousIdeal.toIdeal_injective
      rw [HomogeneousIdeal.toIdeal_comap, HomogeneousIdeal.toIdeal_map,
        Ideal.comap_map_of_surjective f hf]
      exact sup_eq_left.mpr hKer
    have hMap : (HomogeneousIdeal.irrelevant 𝒜).map f ≤ HomogeneousIdeal.irrelevant ℬ := by
      apply (HomogeneousIdeal.map_le_iff_le_comap f).mpr
      refine (HomogeneousIdeal.irrelevant_le 𝒜).mpr fun d hd a ha => ?_
      exact HomogeneousIdeal.mem_irrelevant_of_mem ℬ hd (f.map_mem ha)
    have hRelevant : ¬ HomogeneousIdeal.irrelevant ℬ ≤ Q := by
      intro h
      apply x.not_irrelevant_le
      change HomogeneousIdeal.irrelevant 𝒜 ≤ P
      rw [← hCQ]
      exact HomogeneousIdeal.le_comap_of_map_le f (hMap.trans h)
    let y : ProjectiveSpectrum ℬ := ⟨Q, hQ, hRelevant⟩
    refine ⟨y, ?_⟩
    apply ProjectiveSpectrum.ext
    exact hCQ

end WP.AlgebraicGeometry
