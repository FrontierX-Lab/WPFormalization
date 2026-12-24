import Papers.WP.Proof.External.Classical.ActualSimpleTensorGenerator

/-! Integral squares in characteristic zero ensure integrality after
arbitrary algebraic field extensions. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {F E : Type} [Field F] [Algebra K F] [IsIntegrallyClosedIn K F]
  [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [CharZero K]

/-- A map into a common overfield has trivial kernel. Express each element
using one primitive element, whose minimal polynomial cannot change. -/
theorem common_field_injective {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra F Ω]
    [IsScalarTower K F Ω] (f : F ⊗[K] E →ₐ[F] Ω) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  let j : E →ₐ[K] F ⊗[K] E := Algebra.TensorProduct.includeRight
  let g := (f.restrictScalars K).comp j
  obtain ⟨x, hx⟩ := tensor_primitive_element z
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  change aeval (j x) p = z at hp
  have h : aeval (g x) p = 0 := by
    change aeval (f (j x)) p = 0
    rw [aeval_algHom_apply, hp, hz]
  have hd := minpoly.dvd F (g x) h
  have hgi := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.map g
  rw [minpoly_of_constants F hgi, minpoly.algHom_eq g g.injective] at hd
  obtain ⟨q, hq⟩ := hd
  rw [← hp, hq, map_mul, aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval,
    map_zero, zero_mul]

theorem algebraic_tensor_domain (K F E : Type) [Field K] [CharZero K]
    [Field F] [Algebra K F] [IsIntegrallyClosedIn K F]
    [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] :
    IsDomain (F ⊗[K] E) := by
  let g : E →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let f : F ⊗[K] E →ₐ[F] AlgebraicClosure F :=
    Algebra.TensorProduct.lift (Algebra.ofId F _) g (fun _ _ => Commute.all _ _)
  exact Function.Injective.isDomain f (common_field_injective f)

end WP.NefFoundations.Hyperplane
