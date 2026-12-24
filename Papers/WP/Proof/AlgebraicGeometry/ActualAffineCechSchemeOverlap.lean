import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTensorNormalization
import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The two normalized scalar structures describe the same actual affine
Čech overlap scheme, with its literal projections and diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev K := S ⊗[R] S

/-- The left projection of the affine tensor-scheme overlap. -/
abbrev affineOverlapLeft : Spec (CommRingCat.of (K R S)) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (K R S)))

/-- The right projection is the map of spectra of the second original tensor inclusion. -/
abbrev affineOverlapRight : Spec (CommRingCat.of (K R S)) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : S →+* K R S))

/-- The normalized right scalar ring gives the literal same right projection. -/
theorem affineOverlapRight_eq_scalarMap : affineOverlapRight R S =
    Spec.map (CommRingCat.ofHom (algebraMap S (RightOverlapScalarRing R S))) := rfl

/-- The affine tensor overlap with its two original legs is the actual Cartesian square. -/
theorem affineOverlap_isPullback :
    IsPullback (affineOverlapLeft R S) (affineOverlapRight R S) (cover R S) (cover R S) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S S)

/-- The actual original diagonal is induced by multiplication of the two original scalars. -/
abbrev affineOverlapDiagonal : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (K R S)) :=
  Spec.map (CommRingCat.ofHom (baseChangeFold R S S).toRingHom)

private theorem diagonal_comp (f : S →+* K R S)
    (hf : (baseChangeFold R S S).toRingHom.comp f = RingHom.id S) :
    affineOverlapDiagonal R S ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ := by
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((baseChangeFold R S S).toRingHom.comp f)) = 𝟙 _
  rw [hf]
  exact Spec.map_id _

/-- The original diagonal is a section of the left projection. -/
@[reassoc]
theorem affineOverlapDiagonal_left : affineOverlapDiagonal R S ≫ affineOverlapLeft R S = 𝟙 _ := by
  apply diagonal_comp R S
  ext s
  change baseChangeFold R S S (s ⊗ₜ[R] (1 : S)) = s
  rw [baseChangeFold_tmul, smul_eq_mul, mul_one]

/-- The original diagonal is also a section of the right projection. -/
@[reassoc]
theorem affineOverlapDiagonal_right : affineOverlapDiagonal R S ≫ affineOverlapRight R S = 𝟙 _ := by
  apply diagonal_comp R S
  ext s
  change baseChangeFold R S S ((1 : S) ⊗ₜ[R] s) = s
  rw [baseChangeFold_tmul, one_smul]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
