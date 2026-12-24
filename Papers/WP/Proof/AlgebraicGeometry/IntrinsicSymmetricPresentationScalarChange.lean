import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarChart
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricAlgebraGrading
import Papers.WP.Proof.AlgebraicGeometry.MarkedSymmetricAlgebraScalarChange

/-! Formation of the intrinsic homogeneous symmetric presentation commutes with arbitrary scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 1024

open Algebra TensorProduct WP.Geometry
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R S M : Type) [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M] [Module R M]

private abbrev N := S ⊗[R] M
private abbrev Q := SymmetricPresentation R M
private abbrev Q' := SymmetricPresentation S (N R S M)
private abbrev G := symmetricPresentationGrading R M
private abbrev H := symmetricPresentationGrading S (N R S M)

local instance intrinsicOriginalPresentationGrading : GradedAlgebra (G R M) :=
  symmetricPresentation_gradedAlgebra R M

local instance intrinsicChangedPresentationGrading : GradedAlgebra (H R S M) :=
  symmetricPresentation_gradedAlgebra S (N R S M)

/-- The canonical scalar comparison on the actual symmetric presentations. -/
def symmetricPresentationScalarChange : S ⊗[R] Q R M ≃ₐ[S] Q' R S M :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (symmetricPresentationEquiv R M).symm).trans
    ((symmetricAlgebraScalarChange (LinearEquiv.refl S (N R S M))).trans
      (symmetricPresentationEquiv S (N R S M)))

/-- Each actual degree-one generator changes to the generator of the original module tensor. -/
theorem symmetricPresentationScalarChange_tmul_generator (s : S) (m : M) :
    symmetricPresentationScalarChange R S M (s ⊗ₜ[R] symmetricPresentationGenerator R M m) =
      symmetricPresentationGenerator S (N R S M) (s ⊗ₜ[R] m) := by
  rw [← symmetricPresentationEquiv_ι R M m, symmetricPresentationScalarChange,
    AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change ((symmetricAlgebraScalarChange (LinearEquiv.refl S (N R S M))).trans
      (symmetricPresentationEquiv S (N R S M)))
      (s ⊗ₜ[R] (symmetricPresentationEquiv R M).symm
        (symmetricPresentationEquiv R M (SymmetricAlgebra.ι R M m))) = _
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply,
    symmetricAlgebraScalarChange_tmul_ι, LinearEquiv.refl_apply, symmetricPresentationEquiv_ι]

private theorem symmetricPresentationScalarChange_includeRight_mem
    (n : ℕ) (x : Q R M) (hx : x ∈ G R M n) :
    symmetricPresentationScalarChange R S M ((1 : S) ⊗ₜ[R] x) ∈ H R S M n := by
  let f := (symmetricPresentationScalarChange R S M).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom
  change f x ∈ H R S M n
  have h₁ : ∀ y ∈ G R M 1, f y ∈ H R S M 1 := by
    intro y hy
    have hOne : G R M 1 = LinearMap.range (symmetricPresentationGenerator R M) :=
      symmetricPresentation_degreeOne R M
    rw [hOne] at hy
    obtain ⟨m, rfl⟩ := hy
    change symmetricPresentationScalarChange R S M ((1 : S) ⊗ₜ[R] symmetricPresentationGenerator R M m) ∈ _
    rw [symmetricPresentationScalarChange_tmul_generator, show H R S M 1 =
      LinearMap.range (symmetricPresentationGenerator S (N R S M)) from symmetricPresentation_degreeOne _ _]
    exact ⟨(1 : S) ⊗ₜ[R] m, rfl⟩
  have hGen : G R M n = G R M 1 ^ n := polynomialQuotient_component_pow (symmetricLinearityIdeal R M) n
  rw [hGen] at hx
  clear hGen
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    change symmetricPresentationScalarChange R S M ((1 : S) ⊗ₜ[R] algebraMap R (Q R M) r) ∈ H R S M 0
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    have hEval : symmetricPresentationScalarChange R S M ((algebraMap R S r) ⊗ₜ[R] (1 : Q R M)) =
        algebraMap S (Q' R S M) (algebraMap R S r) :=
      (symmetricPresentationScalarChange R S M).commutes (algebraMap R S r)
    rw [hEval]
    exact SetLike.algebraMap_mem_graded (H R S M) _
  | add x y i _ _ hx hy => rw [map_add]; exact (H R S M i).add_mem hx hy
  | mem_mul a ha i x _ hx =>
    rw [map_mul]
    simpa only [Nat.add_comm] using SetLike.mul_mem_graded (h₁ a ha) hx

private def symmetricPresentationScalarGradedMap :
    (fun n => (G R M n).baseChange S) →+*ᵍ H R S M where
  toRingHom := (symmetricPresentationScalarChange R S M).toRingHom
  map_mem {n} {_} hx := by
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact symmetricPresentationScalarChange_includeRight_mem R S M n a ha
    | zero => simpa only [map_zero] using (H R S M n).zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact (H R S M n).add_mem hx hy
    | smul s x _ hx =>
      change symmetricPresentationScalarChange R S M (s • x) ∈ H R S M n
      rw [map_smul]
      exact (H R S M n).smul_mem s hx

/-- The scalar comparison identifies every literal homogeneous component in both directions. -/
theorem symmetricPresentationScalarChange_mem_iff (n : ℕ) (x : S ⊗[R] Q R M) :
    symmetricPresentationScalarChange R S M x ∈ H R S M n ↔ x ∈ (G R M n).baseChange S := by
  let f := symmetricPresentationScalarGradedMap R S M
  constructor
  · intro hx
    let h := f.map_directSumDecompose (x := x) (i := n)
    have hEq : f ((DirectSum.decompose (fun n => (G R M n).baseChange S) x n).val) = f x := by
      rw [h]
      exact DirectSum.decompose_of_mem_same (H R S M) hx
    have hx' := (symmetricPresentationScalarChange R S M).injective hEq
    rw [← hx']
    exact (DirectSum.decompose (fun n => (G R M n).baseChange S) x n).property
  · exact f.map_mem

end WP.AlgebraicGeometry
