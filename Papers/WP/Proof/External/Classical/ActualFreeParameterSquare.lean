import Papers.WP.Proof.External.Classical.ActualIncidenceSquareDomain

/-! Adjoining parameters commutes with forming an affine square. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {σ : Type}

local notation "R₀" => MvPolynomial σ K
local notation "B₀" => (R₀ ⊗[K] A)

/-- Adjoin parameters either before or after forming the square. -/
def squareEquiv (K A σ : Type) [Field K] [CommRing A] [Algebra K A] :
    ((MvPolynomial σ K ⊗[K] A) ⊗[MvPolynomial σ K] (MvPolynomial σ K ⊗[K] A)) ≃+*
      MvPolynomial σ (A ⊗[K] A) :=
  let R := MvPolynomial σ K
  let e := Algebra.TensorProduct.cancelBaseChange K R R (R ⊗[K] A) A
  let f := Algebra.TensorProduct.assoc K K R R A A
  let g := Algebra.TensorProduct.comm K R (A ⊗[K] A)
  let h := MvPolynomial.algebraTensorAlgEquiv (σ := σ) K (A ⊗[K] A)
  (e.trans f).toRingEquiv.trans (g.toRingEquiv.trans h.toRingEquiv)

theorem squareEquiv_tmul (p q : R₀) (a b : A) :
    squareEquiv K A σ ((p ⊗ₜ[K] a) ⊗ₜ[R₀] (q ⊗ₜ[K] b)) =
      MvPolynomial.C (a ⊗ₜ[K] b) * MvPolynomial.map (algebraMap K (A ⊗[K] A)) (q * p) := by
  simp only [squareEquiv, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.assoc_tmul,
    Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul,
    MvPolynomial.smul_eq_C_mul]

/-- A parameter times a coordinate gives the same parameter times its
coordinate difference on the product. -/
theorem squareEquiv_difference (i : σ) (a : A) :
    squareEquiv K A σ (difference R₀ (MvPolynomial.X i ⊗ₜ[K] a)) =
      MvPolynomial.C (difference K a) * MvPolynomial.X i := by
  rw [difference, map_sub, show (1 : B₀) = 1 ⊗ₜ[K] 1 from rfl,
    squareEquiv_tmul, squareEquiv_tmul, one_mul, mul_one, MvPolynomial.map_X,
    difference, map_sub, sub_mul]

end WP.NefFoundations.Hyperplane
