import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantArbitraryBaseChange

/-! The three original projections and their normalized unit equation are
preserved by arbitrary affine scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]

local notation "BC" => T ⊗[A] B

private abbrev step : B →ₐ[A] BC := Algebra.TensorProduct.includeRight (R := A)

private theorem pair_tmul (x y : B) :
    affineCechPairBaseChange A B T (x ⊗ₜ[A] y) =
      (step x : BC) ⊗ₜ[T] step y := by
  simp [affineCechPairBaseChange, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Map all three original coefficients to the triple overlap after change
of scalar ring. -/
def affineCechTripleBaseChange : B ⊗[A] (B ⊗[A] B) →ₐ[A] BC ⊗[T] (BC ⊗[T] BC) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := T) (S := T)).restrictScalars A).comp step)
    (((Algebra.TensorProduct.includeRight (R := T)).restrictScalars A).comp
      (affineCechPairBaseChange A B T))
    fun _ _ => Commute.all _ _

private theorem triple_tmul (x : B) (p : B ⊗[A] B) :
    affineCechTripleBaseChange (x ⊗ₜ[A] p) =
      (step x : BC) ⊗ₜ[T] affineCechPairBaseChange A B T p := by
  simp [affineCechTripleBaseChange, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The first two projections commute with extending scalars. -/
theorem affineCechTripleBaseChange_apply₁₂ (p : B ⊗[A] B) :
    affineCechTripleBaseChange (affineLineCech₁₂ p) =
      affineLineCech₁₂ (affineCechPairBaseChange A B T p) := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, triple_tmul, pair_tmul, map_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The first and last projections commute with extending scalars. -/
theorem affineCechTripleBaseChange_apply₁₃ (p : B ⊗[A] B) :
    affineCechTripleBaseChange (affineLineCech₁₃ p) =
      affineLineCech₁₃ (affineCechPairBaseChange A B T p) := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, triple_tmul, pair_tmul, map_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The last two projections commute with extending scalars. -/
theorem affineCechTripleBaseChange_apply₂₃ (p : B ⊗[A] B) :
    affineCechTripleBaseChange (affineLineCech₂₃ p) =
      affineLineCech₂₃ (affineCechPairBaseChange A B T p) := by
  simp only [affineLineCech₂₃, Algebra.TensorProduct.includeRight_apply, triple_tmul, map_one]

/-- Scalar extension preserves the actual affine diagonal. -/
theorem affineCechPairBaseChange_diagonal (p : B ⊗[A] B) :
    affineLineCechDiagonal (affineCechPairBaseChange A B T p) =
      (step (affineLineCechDiagonal p) : BC) := by
  induction p using TensorProduct.inductionOn with
  | tmul x y => simp [pair_tmul, affineLineCechDiagonal, Algebra.TensorProduct.lift_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The mapped transition unit is normalized along the changed diagonal. -/
theorem affineCechUnitBaseChange_diagonal (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1) :
    affineLineCechDiagonal ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) = 1 := by
  change affineLineCechDiagonal (affineCechPairBaseChange A B T _) = 1
  rw [affineCechPairBaseChange_diagonal, hdiag, map_one]

/-- The mapped unit retains the original cocycle equation on the changed triple overlap. -/
theorem affineCechUnitBaseChange_cocycle (u : (B ⊗[A] B)ˣ)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B)) :
    affineLineCech₁₂ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) *
      affineLineCech₂₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) =
      affineLineCech₁₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) := by
  change affineLineCech₁₂ (affineCechPairBaseChange A B T (u : B ⊗[A] B)) *
      affineLineCech₂₃ (affineCechPairBaseChange A B T (u : B ⊗[A] B)) =
    affineLineCech₁₃ (affineCechPairBaseChange A B T (u : B ⊗[A] B))
  have h := congrArg (affineCechTripleBaseChange (T := T)) htriple
  simpa only [map_mul, affineCechTripleBaseChange_apply₁₂, affineCechTripleBaseChange_apply₁₃,
    affineCechTripleBaseChange_apply₂₃] using h

variable [Module.FaithfullyFlat A B]

/-- The original faithfully flat affine line has its canonical comparison
along every change of the base ring. -/
def recoveredAffineLineOfCechUnit_baseChange (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B)) :
    T ⊗[A] recoveredAffineLineOfCechUnit u hdiag htriple ≃ₗ[T]
      recoveredAffineLineOfCechUnit (affineCechUnitBaseChange (T := T) u)
        (affineCechUnitBaseChange_diagonal u hdiag) (affineCechUnitBaseChange_cocycle u htriple) :=
  recoveredAffineLineOfCechUnit_arbitraryBaseChange u hdiag htriple
    (affineCechUnitBaseChange_diagonal u hdiag) (affineCechUnitBaseChange_cocycle u htriple)

end WP.AlgebraicGeometry
