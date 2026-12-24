import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineLineUnitCocycle

/-! Each original map in the affine Čech diagram of an étale algebra is étale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]

/-- A map between étale affine charts over the same base is étale. -/
theorem actualEtaleAlgHom_of_etale [Algebra.Etale A B] [Algebra.Etale A T] (f : B →ₐ[A] T) :
    f.toRingHom.Etale := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let k := Spec.map (CommRingCat.ofHom f.toRingHom)
  let : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let : Etale (k ≫ g) := by
    change Etale (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g)
    dsimp only [g]
    rw [← Spec.map_comp]
    have hf : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom f.toRingHom =
        CommRingCat.ofHom (algebraMap A T) := CommRingCat.hom_ext f.comp_algebraMap
    rw [hf]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (Etale.of_comp k g)

variable (A B) [Algebra.Etale A B]

/-- The pair overlap is the actual étale tensor product over the affine ground. -/
theorem actualEtaleAffineCechPair_etale : Algebra.Etale A (B ⊗[A] B) :=
  Algebra.Etale.comp A B (B ⊗[A] B)

/-- The triple overlap is the actual iterated étale tensor product over the affine ground. -/
theorem actualEtaleAffineCechTriple_etale : Algebra.Etale A (B ⊗[A] (B ⊗[A] B)) := by
  let : Algebra.Etale A (B ⊗[A] B) := actualEtaleAffineCechPair_etale A B
  exact Algebra.Etale.comp A B (B ⊗[A] (B ⊗[A] B))

/-- Both actual affine pair projections are étale ring maps. -/
theorem actualEtaleAffineCechPair_projections :
    (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B)).toRingHom.Etale ∧
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom.Etale := by
  let : Algebra.Etale A (B ⊗[A] B) := actualEtaleAffineCechPair_etale A B
  exact ⟨actualEtaleAlgHom_of_etale _, actualEtaleAlgHom_of_etale _⟩

/-- The affine restrictions to the three pairs and to the actual diagonal are étale. -/
theorem actualEtaleAffineCechRestrictions :
    (affineLineCech₁₂ (R := A) (B := B)).toRingHom.Etale ∧
      (affineLineCech₁₃ (R := A) (B := B)).toRingHom.Etale ∧
      (affineLineCech₂₃ (R := A) (B := B)).toRingHom.Etale ∧
      (affineLineCechDiagonal (R := A) (B := B)).toRingHom.Etale := by
  let : Algebra.Etale A (B ⊗[A] B) := actualEtaleAffineCechPair_etale A B
  let : Algebra.Etale A (B ⊗[A] (B ⊗[A] B)) := actualEtaleAffineCechTriple_etale A B
  exact ⟨actualEtaleAlgHom_of_etale _, actualEtaleAlgHom_of_etale _,
    actualEtaleAlgHom_of_etale _, actualEtaleAlgHom_of_etale _⟩

end WP.AlgebraicGeometry
