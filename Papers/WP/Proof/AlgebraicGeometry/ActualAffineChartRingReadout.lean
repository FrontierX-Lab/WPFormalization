import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Ring maps read from the original commuting diagrams of affine curve charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {B A S M : Type} [CommRing B] [CommRing A] [CommRing S] [CommRing M]
  [Algebra B A] [Algebra B S] [Algebra B M]

private abbrev baseProjection (A : Type) [CommRing A] [Algebra B A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B A))

/-- The coordinate map of an actual affine chart over the same base is its
literal morphism of algebras over that base. -/
def actualAffineOverAlgHom (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A))
    (h : f ≫ baseProjection (B := B) A = baseProjection (B := B) S) : A →ₐ[B] S :=
  { (Spec.preimage f).hom with
    commutes' b := by
      have he : CommRingCat.ofHom (algebraMap B A) ≫ Spec.preimage f =
          CommRingCat.ofHom (algebraMap B S) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        exact h
      exact ConcreteCategory.congr_hom he b }

/-- Taking the spectrum of this coordinate map recovers the original chart. -/
theorem actualAffineOverAlgHom_specMap (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A))
    (h : f ≫ baseProjection (B := B) A = baseProjection (B := B) S) :
    Spec.map (CommRingCat.ofHom (actualAffineOverAlgHom f h).toRingHom) = f :=
  Spec.map_preimage f

/-- An actual étale affine chart yields an étale map of coefficient algebras. -/
theorem actualAffineOverAlgHom_etale (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A))
    (h : f ≫ baseProjection (B := B) A = baseProjection (B := B) S) [Etale f] :
    (actualAffineOverAlgHom f h).toRingHom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [Spec.map_preimage]
  infer_instance

/-- The diagram of the original morphisms gives equality of the corresponding
coordinate compositions over the actual coefficient base. -/
theorem actualAffineOverAlgHom_comp_eq
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A))
    (g : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of S))
    (k : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of A))
    (hf : f ≫ baseProjection (B := B) A = baseProjection (B := B) S)
    (hg : g ≫ baseProjection (B := B) S = baseProjection (B := B) M)
    (hk : k ≫ baseProjection (B := B) A = baseProjection (B := B) M)
    (h : g ≫ f = k) :
    (actualAffineOverAlgHom g hg).comp (actualAffineOverAlgHom f hf) = actualAffineOverAlgHom k hk := by
  apply AlgHom.coe_ringHom_injective
  have he : CommRingCat.ofHom (actualAffineOverAlgHom f hf).toRingHom ≫
      CommRingCat.ofHom (actualAffineOverAlgHom g hg).toRingHom =
      CommRingCat.ofHom (actualAffineOverAlgHom k hk).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, actualAffineOverAlgHom_specMap, actualAffineOverAlgHom_specMap,
      actualAffineOverAlgHom_specMap, h]
  exact congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of M => φ.hom) he

/-- The coordinate readout of an explicitly given affine algebra map recovers
that same algebra map. -/
theorem actualAffineOverAlgHom_of_specMap (φ : A →ₐ[B] S)
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseProjection (B := B) A =
      baseProjection (B := B) S) : actualAffineOverAlgHom (Spec.map (CommRingCat.ofHom φ.toRingHom)) h = φ := by
  apply AlgHom.coe_ringHom_injective
  exact congrArg (fun a : CommRingCat.of A ⟶ CommRingCat.of S => a.hom) (Spec.preimage_map _)

end WP.AlgebraicGeometry
