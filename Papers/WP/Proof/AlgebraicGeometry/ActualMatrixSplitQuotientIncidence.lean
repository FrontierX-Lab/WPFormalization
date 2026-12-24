import Papers.WP.Proof.AlgebraicGeometry.ActualSplitQuotientIncidence
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-! The closed multiplication equation is the condition on the actual quotient kernels. -/

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {a b c d : ℕ}

private abbrev blockProjection (X : Matrix (Fin a) (Fin b) R) :
    ((Fin a → R) × (Fin b → R)) →ₗ[R] Fin a → R :=
  LinearMap.fst R _ _ + Matrix.toLin' X ∘ₗ LinearMap.snd R _ _

private def blockMap (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    ((Fin a → R) × (Fin b → R)) →ₗ[R] ((Fin c → R) × (Fin d → R)) :=
  (Matrix.toLin' A ∘ₗ LinearMap.fst R _ _ + Matrix.toLin' B ∘ₗ LinearMap.snd R _ _).prod
    (Matrix.toLin' C ∘ₗ LinearMap.fst R _ _ + Matrix.toLin' D ∘ₗ LinearMap.snd R _ _)

private theorem target_readout (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R)
    (Y : Matrix (Fin c) (Fin d) R) (x : Fin a → R) (y : Fin b → R) :
    blockProjection Y (blockMap A B C D (x, y)) =
      Matrix.toLin' (A + Y * C) x + Matrix.toLin' (B + Y * D) y := by
  change Matrix.toLin' A x + Matrix.toLin' B y +
      Matrix.toLin' Y (Matrix.toLin' C x + Matrix.toLin' D y) = _
  simp only [map_add, LinearMap.add_apply, Matrix.toLin'_mul_apply]
  abel

/-- The polynomial incidence condition exactly expresses that the specified block map takes
the kernel of the first quotient projection into the kernel of the second. -/
theorem actualMatrixSplitQuotient_incidence (A : Matrix (Fin c) (Fin a) R)
    (B : Matrix (Fin c) (Fin b) R) (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R)
    (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin c) (Fin d) R) :
    Submodule.map (blockMap A B C D) (blockProjection X).ker ≤ (blockProjection Y).ker ↔
      B + Y * D = (A + Y * C) * X := by
  refine (actualSplitQuotient_incidence (Matrix.toLin' X) (Matrix.toLin' Y)
    (blockMap A B C D)).trans ?_
  constructor
  · intro h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    have he := DFunLike.congr_fun h (0, y)
    change blockProjection Y (blockMap A B C D (0, y)) =
      blockProjection Y (blockMap A B C D (0 + Matrix.toLin' X y, 0)) at he
    rw [target_readout, target_readout, map_zero, zero_add, zero_add, map_zero, add_zero] at he
    rw [Matrix.toLin'_mul_apply]
    exact he
  · intro h
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change blockProjection Y (blockMap A B C D (x, y)) =
      blockProjection Y (blockMap A B C D (x + Matrix.toLin' X y, 0))
    rw [target_readout, target_readout, map_zero, add_zero, h, Matrix.toLin'_mul_apply,
      map_add (Matrix.toLin' (A + Y * C))]

end WP.AlgebraicGeometry
