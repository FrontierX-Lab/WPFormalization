import Papers.WP.Proof.External.Classical.ActualTranscendentalDifference

/-! The diagonal coordinate differences of an independent pair form a regular sequence. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable [IsDomain A] [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X
local notation "π" => Algebra.TensorProduct.mapOfCompatibleSMul K[X] K K[X] A A

/-- In the relative square over the first coordinate the second difference
acts injectively, so the pair is regular in the original square. -/
theorem diagonal_regular_pair (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) :
    RegularMod (difference K x₀) (difference K y) := by
  let _ : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hx
  let _ : Module.Flat K[X] A := inferInstance
  intro z hz
  rw [← diagonal_kernel] at hz ⊢
  have he : π (difference K y) = difference K[X] y := by
    rw [difference, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
    rfl
  rw [map_mul, he] at hz
  exact difference_regular hy (hz.trans (mul_zero _).symm)

theorem first_coordinate_difference_ne_zero [Nontrivial (A ⊗[K] A)]
    (hx : Function.Injective (algebraMap K[X] A)) : difference K x₀ ≠ 0 := by
  have h : Transcendental K x₀ := by
    apply transcendental_iff_injective.mpr
    rw [show aeval (R := K) x₀ = IsScalarTower.toAlgHom K K[X] A by
      ext
      rw [aeval_X]
      rfl]
    exact hx
  intro he
  have hr := difference_regular h
  rw [he] at hr
  exact one_ne_zero (hr ((zero_mul _).trans (zero_mul _).symm))

end WP.NefFoundations.Hyperplane
