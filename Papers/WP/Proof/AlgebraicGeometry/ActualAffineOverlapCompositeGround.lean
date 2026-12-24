import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAffineOverlap

/-! Successive affine overlaps of the original curve retain their actual
coefficient maps and exact scalar towers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {S T U : CommRingCat.{u}}

/-- The coefficient action of the exact affine map. -/
@[instance_reducible]
def actualAffineMapAlgebra (k : Spec T ⟶ Spec S) : Algebra S T :=
  (Spec.preimage k).hom.toAlgebra

/-- The spectrum of the actual coefficient action gives the original map. -/
theorem actualAffineMapAlgebra_SpecMap (k : Spec T ⟶ Spec S) :
    letI := actualAffineMapAlgebra k
    Spec.map (CommRingCat.ofHom (algebraMap S T)) = k :=
  Spec.map_preimage _

/-- Successive actual affine maps give the exact scalar tower. -/
theorem actualAffineMapAlgebra_compTower (k : Spec T ⟶ Spec S) (a : Spec U ⟶ Spec T) :
    letI := actualAffineMapAlgebra k
    letI := actualAffineMapAlgebra a
    letI := actualAffineMapAlgebra (a ≫ k)
    IsScalarTower S T U := by
  let := actualAffineMapAlgebra k
  let := actualAffineMapAlgebra a
  let := actualAffineMapAlgebra (a ≫ k)
  apply IsScalarTower.of_algebraMap_eq'
  exact congrArg CommRingCat.Hom.hom (Spec.preimage_comp a k)

/-- The true affine overlap coefficient map retains étaleness. -/
theorem actualAffineMapAlgebra_etale (k : Spec T ⟶ Spec S) [Etale k] :
    letI := actualAffineMapAlgebra k
    Algebra.Etale S T :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    ((actualAffineMapAlgebra_SpecMap k).symm ▸ (inferInstance : Etale k))

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of R)}

/-- The literal affine coefficients of the two original opens have
the common original ground-ring action under their actual inclusion. -/
theorem actualAffineMapAlgebra_groundTower (j : Spec T ⟶ X) (a : Spec U ⟶ Spec T) :
    letI := actualAffineMapAlgebra (j ≫ p)
    letI := actualAffineMapAlgebra a
    letI := actualAffineMapAlgebra ((a ≫ j) ≫ p)
    IsScalarTower R T U := by
  rw [Category.assoc]
  exact actualAffineMapAlgebra_compTower (j ≫ p) a

end WP.AlgebraicGeometry.MarkedCurves
