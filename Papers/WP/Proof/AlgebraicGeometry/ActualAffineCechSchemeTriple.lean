import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineLineUnitCocycle

/-! The spectrum of the original triple tensor carries all three compatible pair maps. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private abbrev Pair := S ⊗[R] S
private abbrev Triple := S ⊗[R] (S ⊗[R] S)

/-- The affine triple overlap restricts to the first two original tensor factors. -/
abbrev affineTriplePair₁₂ : Spec (CommRingCat.of (Triple R S)) ⟶
    Spec (CommRingCat.of (Pair R S)) :=
  Spec.map (CommRingCat.ofHom (affineLineCech₁₂ (R := R) (B := S)).toRingHom)

/-- The affine triple overlap restricts to the first and third original tensor factors. -/
abbrev affineTriplePair₁₃ : Spec (CommRingCat.of (Triple R S)) ⟶
    Spec (CommRingCat.of (Pair R S)) :=
  Spec.map (CommRingCat.ofHom (affineLineCech₁₃ (R := R) (B := S)).toRingHom)

/-- The affine triple overlap restricts to the last two original tensor factors. -/
abbrev affineTriplePair₂₃ : Spec (CommRingCat.of (Triple R S)) ⟶
    Spec (CommRingCat.of (Pair R S)) :=
  Spec.map (CommRingCat.ofHom (affineLineCech₂₃ (R := R) (B := S)).toRingHom)

private theorem pair_base_leg {X : Type} [CommRing X] (f g : Pair R S →+* X)
    (h₁ h₂ : S →+* Pair R S) (H : ∀ s, f (h₁ s) = g (h₂ s)) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom h₁) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom h₂) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext H)

/-- The first two pair charts agree on the middle original base factor. -/
@[reassoc]
theorem affineTriple_middleLeg :
    affineTriplePair₁₂ R S ≫ affineOverlapRight R S =
      affineTriplePair₂₃ R S ≫ affineOverlapLeft R S := by
  apply pair_base_leg
  intro s
  change affineLineCech₁₂ ((1 : S) ⊗ₜ[R] s) = (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (1 : S))
  simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply]

/-- The two pair charts containing the first base factor use the same original map. -/
@[reassoc]
theorem affineTriple_firstLeg :
    affineTriplePair₁₂ R S ≫ affineOverlapLeft R S =
      affineTriplePair₁₃ R S ≫ affineOverlapLeft R S := by
  apply pair_base_leg
  intro s
  change affineLineCech₁₂ (s ⊗ₜ[R] (1 : S)) = affineLineCech₁₃ (s ⊗ₜ[R] (1 : S))
  simp only [affineLineCech₁₂, affineLineCech₁₃, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one]

/-- The two pair charts containing the last base factor use the same original map. -/
@[reassoc]
theorem affineTriple_lastLeg :
    affineTriplePair₂₃ R S ≫ affineOverlapRight R S =
      affineTriplePair₁₃ R S ≫ affineOverlapRight R S := by
  apply pair_base_leg
  intro s
  change (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s) = affineLineCech₁₃ ((1 : S) ⊗ₜ[R] s)
  simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.includeRight_apply]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
