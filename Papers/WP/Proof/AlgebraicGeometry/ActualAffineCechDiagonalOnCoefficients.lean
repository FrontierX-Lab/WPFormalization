import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechDiagonalNormalization

/-! Restriction to the actual affine diagonal can be checked on the
original section coefficients. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "Dleft" => leftOverlapSectionDiagonal (R := R) (S := S) (A := A)
local notation "Dright" => rightOverlapSectionDiagonal (R := R) (S := S) (A := A)

/-- The two diagonal maps take the same actual double-base scalar to
multiplication of the original pair of tensor factors. -/
theorem overlapSectionDiagonal_algebraMap (k : K) :
    Dright (algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from k)) =
      Dleft (algebraMap K (K ⊗[S] A) k) := rfl

/-- An actual overlap comparison preserving the original ground scalar
satisfies the diagonal equation if it does so on the original section coefficients. -/
theorem overlapSectionDiagonal_agree_of_coefficients
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A))
    (he : ∀ k : K, e (algebraMap K (K ⊗[S] A) k) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from k))
    (hcoeff : ∀ a : A, Dright (e ((1 : K) ⊗ₜ[S] a)) =
      Dleft ((1 : K) ⊗ₜ[S] a))
    (y : K ⊗[S] A) :
    Dright (e y) = Dleft y := by
  induction y using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, hx, hz]
  | tmul k a =>
    have hk : (k ⊗ₜ[S] a) = (algebraMap K (K ⊗[S] A) k) * ((1 : K) ⊗ₜ[S] a) := by
      change (k ⊗ₜ[S] a) = (k ⊗ₜ[S] (1 : A)) * ((1 : K) ⊗ₜ[S] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hk, map_mul, map_mul, map_mul, he, hcoeff, overlapSectionDiagonal_algebraMap]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
