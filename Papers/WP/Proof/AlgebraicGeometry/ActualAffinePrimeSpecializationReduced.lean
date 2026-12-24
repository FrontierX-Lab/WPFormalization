import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Specialization and covering on the original affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}}

set_option maxHeartbeats 1400000 in
-- The proof compares the tensor pushout and two geometric pullback squares.
/-- On an actual affine chart of a flat family with geometrically reduced fibres,
reduction modulo any base prime gives a reduced ring. -/
theorem actualAffinePrimeSpecialization_reduced
    (g : Y ⟶ S) [Flat g] [GeometricallyReduced g]
    {R A : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    (u : Spec (CommRingCat.of R) ⟶ S) (v : Spec (CommRingCat.of A) ⟶ Y)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (e : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ u = v ≫ g)
    (p : PrimeSpectrum R) :
    _root_.IsReduced (A ⧸ p.asIdeal.map (algebraMap R A)) := by
  let B := R ⧸ p.asIdeal
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let b := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let c := b ≫ u
  let w := pullback.map f b g c v (𝟙 _) u e (Category.id_comp c).symm
  have : AlgebraicGeometry.IsReduced (pullback f b) :=
    isReduced_of_isOpenImmersion w
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R A B)
  have ht : _root_.IsReduced (A ⊗[R] B) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion sq.isoPullback.hom)
  let t := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A p.asIdeal
  exact isReduced_of_injective t.toRingEquiv.toRingHom t.injective

set_option maxHeartbeats 850000 in
-- The affine-open restrictions and the corresponding spectra are dependent types.
/-- A surjection of schemes induces a joint surjection over any affine target
open by taking all affine source opens mapping into it. -/
theorem actualAffineCover_of_surjective (f : X ⟶ Y) [Surjective f]
    (V : Y.affineOpens) (q : PrimeSpectrum Γ(Y, V.val)) :
    ∃ W : {W : X.affineOpens // W.val ≤ f ⁻¹ᵁ V.val},
      ∃ z : PrimeSpectrum Γ(X, W.val.val),
        PrimeSpectrum.comap (f.appLE V.val W.val.val W.property).hom z = q := by
  obtain ⟨x, hx⟩ := f.surjective (V.property.fromSpec q)
  have hxV : x ∈ f ⁻¹ᵁ V.val := by
    change f x ∈ V.val
    rw [hx]
    have he : V.property.fromSpec q ∈ Set.range V.property.fromSpec := ⟨q, rfl⟩
    rw [V.property.range_fromSpec] at he
    exact he
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV : W ≤ f ⁻¹ᵁ V.val⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V.val).isOpen
  obtain ⟨z, hz⟩ : x ∈ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    exact hxW
  refine ⟨⟨⟨W, hW⟩, hWV⟩, z, ?_⟩
  change Spec.map (f.appLE V.val W hWV) z = q
  apply V.property.fromSpec.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f V.property hW,
    Scheme.Hom.comp_apply, hz, hx]

end WP.AlgebraicGeometry.MarkedCurves
