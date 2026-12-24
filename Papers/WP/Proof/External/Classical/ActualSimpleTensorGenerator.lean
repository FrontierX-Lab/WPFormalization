import Papers.WP.Proof.External.Classical.ActualSimpleRootDescent

/-! Each element of a tensor product with an algebraic extension in
characteristic zero uses one primitive element in the second factor. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]

local notation "ι₁" => Algebra.TensorProduct.includeRight (R := K) (A := A) (B := E)

/-- An inclusion of simple subextensions carries over to the generated
subalgebras after an arbitrary base change. -/
theorem right_adjoin_le (A : Type) [CommRing A] [Algebra K A] {x y : E}
    (hx : x ∈ IntermediateField.adjoin K ({y} : Set E)) :
    Algebra.adjoin A {Algebra.TensorProduct.includeRight (R := K) (A := A) x} ≤
      Algebra.adjoin A {Algebra.TensorProduct.includeRight (R := K) (A := A) y} := by
  apply Algebra.adjoin_singleton_le
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic y), Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  refine ⟨p.map (algebraMap K A), ?_⟩
  let j : E →ₐ[K] A ⊗[K] E := Algebra.TensorProduct.includeRight
  change aeval (j y) (p.map (algebraMap K A)) = j x
  change aeval y p = x at hp
  rw [aeval_map_algebraMap, aeval_algHom_apply, hp]

theorem tensor_primitive_element [CharZero K] (z : A ⊗[K] E) :
    ∃ x : E, z ∈ Algebra.adjoin A {ι₁ x} := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨b, ?_⟩
    let S := Algebra.adjoin A {ι₁ b}
    have h := S.mul_mem (S.algebraMap_mem a)
      (show ι₁ b ∈ S from Algebra.subset_adjoin (Set.mem_singleton _))
    simpa [S, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul] using h
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    obtain ⟨w, hw⟩ := Field.primitive_element_inf_aux K x y
    have hs := IntermediateField.subset_adjoin K ({x, y} : Set E)
    rw [hw] at hs
    exact ⟨w, Subalgebra.add_mem _ (right_adjoin_le A (hs (by simp : x ∈ ({x, y} : Set E))) hx)
      (right_adjoin_le A (hs (by simp : y ∈ ({x, y} : Set E))) hy)⟩

end WP.NefFoundations.Hyperplane
