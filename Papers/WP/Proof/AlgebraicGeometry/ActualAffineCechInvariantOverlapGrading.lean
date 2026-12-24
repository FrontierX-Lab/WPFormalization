import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantOverlap
import Papers.WP.Proof.AlgebraicGeometry.AffineGradedAlgebraEffectiveDescent

/-! The invariant overlap comparison respects each original degree after
the scalar extension to the actual common ground ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Module.Flat R S]
    (D : Datum (R := R) (S := S) (A := A))
    (G : ℕ → Submodule S A) [GradedAlgebra G]
    (K : Type) [CommRing K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]

local notation "B" => D.toDescent.invariant
local notation "I" => D.toDescent.invariantGrade G
local notation "IK" => (fun n => Submodule.baseChange K (I n))
local notation "GK" => (fun n => Submodule.baseChange K (G n))

section Graded

variable [GradedAlgebra (D.toDescent.invariantGrade G)]

private def includeInvariantInOverlap : I →ₐᵍ[R] (fun n => Submodule.restrictScalars R (GK n)) where
  __ := ((Algebra.TensorProduct.includeRight : A →ₐ[S] K ⊗[S] A).restrictScalars R).comp
    D.toDescent.invariant.val
  map_mem h := Submodule.tmul_mem_baseChange_of_mem 1 h

private def invariantOverlapGradedMap : IK →ₐᵍ[K] GK :=
  GradedAlgHom.liftEquiv I GK (includeInvariantInOverlap D G K)

private theorem invariantOverlapGradedMap_apply (z : K ⊗[R] B) :
    invariantOverlapGradedMap D G K z = invariantOverlapEquiv D K z := by
  let f := invariantOverlapGradedMap D G K
  have hR : f.toAlgHom.restrictScalars R = invariantOverlapMap D K := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro k
      change f (k ⊗ₜ[R] 1) = invariantOverlapMap D K (k ⊗ₜ[R] 1)
      rw [invariantOverlapMap_tmul]
      exact f.toAlgHom.commutes k
    · apply AlgHom.ext
      intro b
      change f (1 ⊗ₜ[R] b) = invariantOverlapMap D K (1 ⊗ₜ[R] b)
      rw [invariantOverlapMap_tmul]
      change GradedAlgHom.liftEquiv I GK (includeInvariantInOverlap D G K) (1 ⊗ₜ[R] b) = _
      rw [GradedAlgHom.liftEquiv_tmul, one_smul]
      rfl
  exact DFunLike.congr_fun (hR.trans (invariantOverlapEquiv_toAlgHom D K).symm) z

end Graded

/-- The recovered invariant overlap equivalence keeps and detects the
original degree at every common affine base ring. -/
theorem invariantOverlapEquiv_mem_grade
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.toDescent.coaction a ∈ ((G n).restrictScalars R).baseChange S)
    (n : ℕ) (z : K ⊗[R] B) :
    invariantOverlapEquiv D K z ∈ GK n ↔ z ∈ IK n := by
  let : GradedAlgebra I := D.toDescent.invariantGradedAlgebra G hD
  let f := invariantOverlapGradedMap D G K
  have he (w : K ⊗[R] B) : f w = invariantOverlapEquiv D K w :=
    invariantOverlapGradedMap_apply D G K w
  constructor
  · intro hz
    have hf : f z ∈ GK n := (he z).symm ▸ hz
    have h := map_directSumDecompose IK GK f (x := z) (i := n)
    rw [DirectSum.decompose_of_mem_same GK hf, he, he] at h
    rw [← (invariantOverlapEquiv D K).injective h]
    exact (DirectSum.decompose IK z n).property
  · intro hz
    rw [← he]
    exact f.map_mem hz

end WP.AlgebraicGeometry.AffineDescent.AffineCech
