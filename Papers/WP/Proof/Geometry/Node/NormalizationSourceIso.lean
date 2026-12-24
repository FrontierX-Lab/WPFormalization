import Mathlib.AlgebraicGeometry.Normalization

/-! Relative normalization is invariant under an actual source isomorphism.
The maps are built from the existing normalizationDesc and its uniqueness. -/
noncomputable section
namespace WP.Geometry.NormalizationTransport
open AlgebraicGeometry CategoryTheory

universe u
variable {S S' X : Scheme.{u}} (f : S ⟶ X) (f' : S' ⟶ X)
variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
variable (e : S' ≅ S) (h : f' = e.hom ≫ f)

def forward : f'.normalization ⟶ f.normalization :=
  f'.normalizationDesc (e.hom ≫ f.toNormalization) f.fromNormalization (by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
    exact h)

def backward : f.normalization ⟶ f'.normalization :=
  f.normalizationDesc (e.inv ≫ f'.toNormalization) f'.fromNormalization (by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, h]
    simp)

@[reassoc] theorem forward_from : forward f f' e h ≫ f.fromNormalization = f'.fromNormalization :=
  f'.normalizationDesc_comp _ _ _

@[reassoc] theorem forward_to : f'.toNormalization ≫ forward f f' e h = e.hom ≫ f.toNormalization :=
  f'.toNormalization_normalizationDesc _ _ _

@[reassoc] theorem backward_from : backward f f' e h ≫ f'.fromNormalization = f.fromNormalization :=
  f.normalizationDesc_comp _ _ _

@[reassoc] theorem backward_to : f.toNormalization ≫ backward f f' e h =
    e.inv ≫ f'.toNormalization :=
  f.toNormalization_normalizationDesc _ _ _

def sourceIso : f'.normalization ≅ f.normalization where
  hom := forward f f' e h
  inv := backward f f' e h
  hom_inv_id := by
    apply Scheme.Hom.normalization.hom_ext f' _ _ f'.fromNormalization
    · rw [Category.comp_id, ← Category.assoc, forward_to, Category.assoc, backward_to,
        ← Category.assoc, e.hom_inv_id, Category.id_comp]
    · rw [Category.assoc, backward_from, forward_from]
    · simp
  inv_hom_id := by
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · rw [Category.comp_id, ← Category.assoc, backward_to, Category.assoc, forward_to,
        ← Category.assoc, e.inv_hom_id, Category.id_comp]
    · rw [Category.assoc, forward_from, backward_from]
    · simp

@[reassoc] theorem sourceIso_hom_from : (sourceIso f f' e h).hom ≫ f.fromNormalization =
    f'.fromNormalization := forward_from f f' e h

@[reassoc] theorem sourceIso_to_hom : f'.toNormalization ≫ (sourceIso f f' e h).hom =
    e.hom ≫ f.toNormalization := forward_to f f' e h

@[reassoc] theorem sourceIso_inv_from : (sourceIso f f' e h).inv ≫ f'.fromNormalization =
    f.fromNormalization := backward_from f f' e h

@[reassoc] theorem sourceIso_to_inv : f.toNormalization ≫ (sourceIso f f' e h).inv =
    e.inv ≫ f'.toNormalization := backward_to f f' e h

end WP.Geometry.NormalizationTransport
