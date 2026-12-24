import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Naturality of the projective degree-zero structure morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe w

namespace WP.AlgebraicGeometry

variable {A B σ τ : Type w} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ)

/-- A graded ring homomorphism restricts to the degree-zero coefficient rings. -/
def mapGradedDegreeZero : 𝒜 0 →+* ℬ 0 where
  toFun x := ⟨f x.val, f.map_mem x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

private theorem fromZeroRingHom_map {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    (Away.map f a).comp (fromZeroRingHom 𝒜 _) =
      (fromZeroRingHom ℬ _).comp (mapGradedDegreeZero f) := by
  apply RingHom.ext
  intro x
  change Away.map f a (fromZeroRingHom 𝒜 _ x) = fromZeroRingHom ℬ _ (mapGradedDegreeZero f x)
  have h {C : Type w} [CommRing C] {η : Type w} [SetLike η C] [AddSubgroupClass η C]
      {𝒞 : ℕ → η} [GradedRing 𝒞] {c : C} (hc : c ∈ 𝒞 n) (y : 𝒞 0) :
      fromZeroRingHom 𝒞 (Submonoid.powers c) y = Away.mk 𝒞 hc 0 y.val (by simp) := by
    apply HomogeneousLocalization.val_injective
    simp [fromZeroRingHom, Away.val_mk]
  rw [h ha, Away.map_mk]
  exact (h (c := f a) (f.map_mem ha) (mapGradedDegreeZero f x)).symm

/-- The projective scheme map commutes with the structural map to the degree-zero spectrum. -/
theorem proj_map_toSpecZero
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 = Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (mapGradedDegreeZero f)) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun p => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rw [Proj.awayι_comp_map_assoc f hf p.1.2 p.2.val p.2.property, Proj.awayι_toSpecZero, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (fromZeroRingHom_map f p.2.property))

end WP.AlgebraicGeometry
