import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A graded quotient cuts out an actual projective closed subscheme.
The proof uses the graded localization rings, including their nilpotents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

namespace WP.AlgebraicGeometry

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem homogeneous_lift_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {d : ℕ} {b : B} (hb : b ∈ ℬ d) : ∃ a ∈ 𝒜 d, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨DirectSum.decompose 𝒜 a d, (DirectSum.decompose 𝒜 a d).2, ?_⟩
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]

private theorem irrelevant_le_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  refine (HomogeneousIdeal.irrelevant_le ℬ).mpr fun d hd b hb => ?_
  obtain ⟨a, ha, rfl⟩ := homogeneous_lift_of_surjective f hf (d := d) (b := b) hb
  change f a ∈ (Ideal.map f (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
  exact Ideal.mem_map_of_mem f (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd ha)

private theorem away_map_surjective_of_homogeneous_surjectivity
    (f : 𝒜 →+*ᵍ ℬ) (hs : ∀ (d : ℕ) (b : B), b ∈ ℬ d → ∃ a ∈ 𝒜 d, f a = b)
    {d : ℕ} {s : A} (hsd : s ∈ 𝒜 d) : Function.Surjective (Away.map f s) := by
  intro x
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective ℬ (f.2 hsd) x
  obtain ⟨a, ha, rfl⟩ := hs (k • d) b hb
  exact ⟨Away.mk 𝒜 hsd k a ha, Away.map_mk f s hsd k a ha⟩

/-- The genuine Proj map induced by a graded quotient is a closed immersion. -/
theorem actualProj_map_isClosedImmersion_of_homogeneous_surjectivity
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hs : ∀ (d : ℕ) (b : B), b ∈ ℬ d → ∃ a ∈ 𝒜 d, f a = b) :
    IsClosedImmersion (Proj.map f hf) := by
  let C := (Proj.affineOpenCover 𝒜).openCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) C).mpr
  intro t
  let d : ℕ := t.1
  let s : A := t.2
  have hd : 0 < d := t.1.2
  have hsd : s ∈ 𝒜 d := t.2.2
  let j := Proj.awayι 𝒜 s hsd hd
  let i := Proj.awayι ℬ (f s) (f.2 hsd) hd
  let g := Spec.map (CommRingCat.ofHom (Away.map f s))
  have H : IsPullback g i j (Proj.map f hf) := by
    apply IsOpenImmersion.isPullback
    · exact Proj.awayι_comp_map f hf hd s hsd
    · rw [Proj.opensRange_awayι, Proj.map_preimage_basicOpen, Proj.opensRange_awayι]
  change IsClosedImmersion (pullback.snd (Proj.map f hf) j)
  rw [← H.flip.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  exact IsClosedImmersion.spec_of_surjective _
    (away_map_surjective_of_homogeneous_surjectivity f hs hsd)

/-- The morphism of the original projective schemes associated to a
surjective graded ring map. -/
def actualProjMapOfSurjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map f (irrelevant_le_map_of_surjective f hf)

theorem actualProjMapOfSurjective_isClosedImmersion
    (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    IsClosedImmersion (actualProjMapOfSurjective f hf) :=
  actualProj_map_isClosedImmersion_of_homogeneous_surjectivity f
    (irrelevant_le_map_of_surjective f hf) (fun _ _ hb => homogeneous_lift_of_surjective f hf hb)

/-- Any homogeneous element killed by the quotient vanishes on the image
of the actual Proj morphism. -/
theorem actualProj_map_image_disjoint_basicOpen_of_map_eq_zero (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {s : A} (hs : f s = 0) :
    Disjoint (Set.range (Proj.map f hf)) (Proj.basicOpen 𝒜 s : Set (Proj 𝒜)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ hy
  have hy' : y ∈ (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen 𝒜 s := hy
  rw [Proj.map_preimage_basicOpen, hs, Proj.basicOpen_zero] at hy'
  exact TopologicalSpace.Opens.mem_bot.mp hy'

end WP.AlgebraicGeometry
