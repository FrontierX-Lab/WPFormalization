import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition

/-! The three original scalar structures on the same triple affine
coordinate ring and their actual maps of spectra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private abbrev T := S ⊗[R] (S ⊗[R] S)

/-- The same original triple affine ring with scalar action through its middle factor. -/
def MiddleTripleScalarRing : Type := T R S

/-- The same original triple affine ring with scalar action through its last factor. -/
def LastTripleScalarRing : Type := T R S

local notation "D₂" => MiddleTripleScalarRing R S
local notation "D₃" => LastTripleScalarRing R S

instance : CommRing D₂ := inferInstanceAs (CommRing (T R S))
instance : CommRing D₃ := inferInstanceAs (CommRing (T R S))
instance : Algebra R D₂ := inferInstanceAs (Algebra R (T R S))
instance : Algebra R D₃ := inferInstanceAs (Algebra R (T R S))

private def swapMiddle : T R S ≃ₐ[R] T R S := exchangeFirstTwo

private def swapTail : T R S ≃ₐ[R] T R S :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
    (Algebra.TensorProduct.comm R S S)

private def moveLastFirst : T R S ≃ₐ[R] T R S := (swapTail R S).trans (swapMiddle R S)

instance : Algebra S D₂ :=
  (((swapMiddle R S).symm.toRingEquiv.toRingHom).comp (algebraMap S (T R S))).toAlgebra

instance : Algebra S D₃ :=
  (((moveLastFirst R S).symm.toRingEquiv.toRingHom).comp (algebraMap S (T R S))).toAlgebra

instance : IsScalarTower R S D₂ := IsScalarTower.of_algebraMap_eq fun r => by
  change algebraMap R (T R S) r =
    (swapMiddle R S).symm (algebraMap S (T R S) (algebraMap R S r))
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

instance : IsScalarTower R S D₃ := IsScalarTower.of_algebraMap_eq fun r => by
  change algebraMap R (T R S) r =
    (moveLastFirst R S).symm (algebraMap S (T R S) (algebraMap R S r))
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

private def middleOverFirst : D₂ ≃ₐ[S] T R S where
  __ := (swapMiddle R S).toRingEquiv
  commutes' s := (swapMiddle R S).apply_symm_apply (algebraMap S (T R S) s)

private def lastOverFirst : D₃ ≃ₐ[S] T R S where
  __ := (moveLastFirst R S).toRingEquiv
  commutes' s := (moveLastFirst R S).apply_symm_apply (algebraMap S (T R S) s)

instance [Module.Flat R S] : Module.Flat S D₂ :=
  Module.Flat.of_linearEquiv (middleOverFirst R S).toLinearEquiv

instance [Module.Flat R S] : Module.Flat S D₃ :=
  Module.Flat.of_linearEquiv (lastOverFirst R S).toLinearEquiv

/-- The middle scalar map reads the literal second tensor factor. -/
theorem middleTriple_algebraMap (s : S) :
    (show T R S from algebraMap S D₂ s) = (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (1 : S)) := by
  apply (swapMiddle R S).injective
  change (swapMiddle R S) ((swapMiddle R S).symm (algebraMap S (T R S) s)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (exchangeFirstTwo_tmul (R := R) (1 : S) s (1 : S)).symm

/-- The last scalar map reads the literal third tensor factor. -/
theorem lastTriple_algebraMap (s : S) :
    (show T R S from algebraMap S D₃ s) = (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s) := by
  apply (moveLastFirst R S).injective
  change (moveLastFirst R S) ((moveLastFirst R S).symm (algebraMap S (T R S) s)) = _
  rw [AlgEquiv.apply_symm_apply]
  unfold moveLastFirst swapTail swapMiddle
  rw [AlgEquiv.trans_apply]
  change (s ⊗ₜ[R] (1 : S ⊗[R] S)) = exchangeFirstTwo
    (Algebra.TensorProduct.map (AlgHom.id R S) (Algebra.TensorProduct.comm R S S).toAlgHom
      ((1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s)))
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.comm_tmul, exchangeFirstTwo_tmul]
  rfl

/-- The original first base map on the triple spectrum is the first scalar structure. -/
theorem affineTriple_first_scalarMap :
    affineTriplePair₁₂ R S ≫ affineOverlapLeft R S =
      Spec.map (CommRingCat.ofHom (algebraMap S (T R S))) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext s
  change affineLineCech₁₂ (s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : S ⊗[R] S)
  simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- The original middle base map on the triple spectrum is the middle scalar structure. -/
theorem affineTriple_middle_scalarMap :
    affineTriplePair₁₂ R S ≫ affineOverlapRight R S =
      Spec.map (CommRingCat.ofHom (algebraMap S D₂)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext s
  change affineLineCech₁₂ ((1 : S) ⊗ₜ[R] s) = (show T R S from algebraMap S D₂ s)
  rw [middleTriple_algebraMap]
  simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply]

/-- The original last base map on the triple spectrum is the last scalar structure. -/
theorem affineTriple_last_scalarMap :
    affineTriplePair₂₃ R S ≫ affineOverlapRight R S =
      Spec.map (CommRingCat.ofHom (algebraMap S D₃)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext s
  change (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s) = (show T R S from algebraMap S D₃ s)
  exact (lastTriple_algebraMap R S s).symm

/-- Move the middle scalar factor to the front without changing the actual triple algebra. -/
abbrev middleTripleOverFirst : D₂ ≃ₐ[S] T R S := middleOverFirst R S

/-- Move the last scalar factor to the front while keeping the remaining factor order. -/
abbrev lastTripleOverFirst : D₃ ≃ₐ[S] T R S := lastOverFirst R S

/-- The middle comparison exchanges the first two displayed scalar factors. -/
theorem middleTripleOverFirst_tmul (s t u : S) :
    middleTripleOverFirst R S (show D₂ from s ⊗ₜ[R] (t ⊗ₜ[R] u)) =
      t ⊗ₜ[R] (s ⊗ₜ[R] u) := by
  change swapMiddle R S (s ⊗ₜ[R] (t ⊗ₜ[R] u)) = _
  exact exchangeFirstTwo_tmul (R := R) s t u

/-- The last comparison moves the last factor before the two displayed scalar factors. -/
theorem lastTripleOverFirst_tmul (s t u : S) :
    lastTripleOverFirst R S (show D₃ from s ⊗ₜ[R] (t ⊗ₜ[R] u)) =
      u ⊗ₜ[R] (s ⊗ₜ[R] t) := by
  change exchangeFirstTwo
    (Algebra.TensorProduct.map (AlgHom.id R S) (Algebra.TensorProduct.comm R S S).toAlgHom
      (s ⊗ₜ[R] (t ⊗ₜ[R] u))) = _
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.comm_tmul, exchangeFirstTwo_tmul]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
