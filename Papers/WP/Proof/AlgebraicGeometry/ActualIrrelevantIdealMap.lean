import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps

/-! A surjective graded map preserves the actual irrelevant ideal. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubmonoidClass σ A] [SetLike τ B] [AddSubmonoidClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The image of the irrelevant ideal is the target irrelevant ideal, using
surjectivity on the full rings and the induced lifts in each degree. -/
theorem actualIrrelevantIdeal_map_eq_of_surjective
    (q : 𝒜 →+*ᵍ ℬ) (hq : Function.Surjective q) :
    (HomogeneousIdeal.irrelevant 𝒜).map q = HomogeneousIdeal.irrelevant ℬ := by
  apply le_antisymm
  · apply HomogeneousIdeal.map_le_of_le_comap
    refine (HomogeneousIdeal.irrelevant_le 𝒜).mpr ?_
    intro d hd a ha
    change q a ∈ HomogeneousIdeal.irrelevant ℬ
    exact HomogeneousIdeal.mem_irrelevant_of_mem ℬ hd (q.2 ha)
  · refine (HomogeneousIdeal.irrelevant_le ℬ).mpr ?_
    intro d hd b hb
    obtain ⟨a, rfl⟩ := hq b
    let a₀ := DirectSum.decompose 𝒜 a d
    have ha₀ : q (a₀ : A) = q a := by
      change q (DirectSum.decompose 𝒜 a d : A) = q a
      rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]
    change q a ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map q
    rw [← ha₀]
    exact Ideal.mem_map_of_mem q (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd a₀.property)

end WP.AlgebraicGeometry
