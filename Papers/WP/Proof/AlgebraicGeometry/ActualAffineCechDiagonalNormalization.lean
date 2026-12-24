import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition
import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent

/-! Comparing the two actual affine overlap restrictions to the
diagonal gives the normalized affine descent counit equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "D₀" => S ⊗[R] S
local notation "D₁" => RightOverlapScalarRing R S
local notation "E₀" => normalizeLeftOverlap (R := R) (S := S) (A := A)
local notation "E₁" => normalizeRightOverlap (R := R) (S := S) (A := A)

private def rightDiagonalGround : D₁ →ₐ[S] S where
  __ := (baseChangeFold R S S).toRingHom
  commutes' s := by
    change baseChangeFold R S S ((1 : S) ⊗ₜ[R] s) = s
    rw [baseChangeFold_tmul, one_smul]

/-- Diagonal restriction on the actual left overlap uses multiplication of
its two literal scalar factors and the original ground action on sections. -/
def leftOverlapSectionDiagonal : (D₀ ⊗[S] A) →ₐ[S] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId S A).comp (baseChangeFold R S S))
    (AlgHom.id S A) (fun _ _ => Commute.all _ _)

/-- The original right overlap uses the same diagonal ground map. -/
def rightOverlapSectionDiagonal : (D₁ ⊗[S] A) →ₐ[S] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId S A).comp (rightDiagonalGround (R := R) (S := S)))
    (AlgHom.id S A) (fun _ _ => Commute.all _ _)

/-- Diagonal restriction in the normalized left coordinates is the ordinary affine fold. -/
theorem leftOverlapSectionDiagonal_eq (x : D₀ ⊗[S] A) :
    leftOverlapSectionDiagonal x = baseChangeFold R S A (E₀ x) := by
  induction x using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul z a =>
    induction z using TensorProduct.inductionOn with
    | add v w hv hw => simp only [TensorProduct.add_tmul, map_add, hv, hw]
    | tmul s t =>
      rw [normalizeLeftOverlap_tmul, baseChangeFold_tmul, smul_smul]
      change algebraMap S A (s * t) * a = _
      rw [mul_comm s t, Algebra.smul_def]

/-- Diagonal restriction in the normalized right coordinates is the same affine fold. -/
theorem rightOverlapSectionDiagonal_eq (x : D₁ ⊗[S] A) :
    rightOverlapSectionDiagonal x = baseChangeFold R S A (E₁ x) := by
  induction x using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul z a =>
    change S ⊗[R] S at z
    induction z using TensorProduct.inductionOn with
    | add v w hv hw => simp only [TensorProduct.add_tmul, map_add, hv, hw]
    | tmul s t =>
      rw [normalizeRightOverlap_tmul, baseChangeFold_tmul, smul_smul]
      change algebraMap S A (s * t) * a = _
      rw [Algebra.smul_def]

/-- The equality of actual overlap restrictions to the original diagonal
is the diagonal equation for the normalized affine Čech comparison. -/
theorem normalizedOverlapTransition_diagonal
    (e : (D₀ ⊗[S] A) ≃ₐ[R] (D₁ ⊗[S] A))
    (he : ∀ y, rightOverlapSectionDiagonal (e y) = leftOverlapSectionDiagonal y)
    (x : S ⊗[R] A) :
    baseChangeFold R S A (normalizedOverlapTransition e x) = baseChangeFold R S A x := by
  unfold normalizedOverlapTransition
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← rightOverlapSectionDiagonal_eq, he,
    leftOverlapSectionDiagonal_eq, AlgEquiv.apply_symm_apply]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
