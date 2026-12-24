import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTensorNormalization

/-! The actual two overlap coefficient maps become the scalar exchange
required by the normalized affine Čech descent datum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "E" => normalizeLeftOverlap (R := R) (S := S) (A := A)
local notation "E₂" => normalizeRightOverlap (R := R) (S := S) (A := A)

/-- The original overlap comparison in the normalized coordinates for both actual legs. -/
def normalizedOverlapTransition (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A)) :
    (S ⊗[R] A) ≃ₐ[R] (S ⊗[R] A) :=
  (E).symm.trans (e.trans (E₂))

/-- The scalar from the source base leg becomes the original scalar in the target section ring. -/
theorem normalizedOverlapTransition_sourceScalar
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A))
    (he : ∀ x : K, e (algebraMap K (K ⊗[S] A) x) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from x)) (s : S) :
    normalizedOverlapTransition e (s ⊗ₜ[R] (1 : A)) = (1 : S) ⊗ₜ[R] algebraMap S A s := by
  calc
    _ = E₂ (e (algebraMap K (K ⊗[S] A) ((1 : S) ⊗ₜ[R] s))) := by
      simp only [normalizedOverlapTransition, AlgEquiv.trans_apply, normalizeLeftOverlap_symm_tmul]
      rfl
    _ = _ := by rw [he, normalizeRightOverlap_algebraMap_tmul]

/-- The original scalar action on the source section ring moves to the target base leg. -/
theorem normalizedOverlapTransition_targetScalar
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A))
    (he : ∀ x : K, e (algebraMap K (K ⊗[S] A) x) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from x)) (s : S) :
    normalizedOverlapTransition e ((1 : S) ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] (1 : A) := by
  have hs : (E).symm ((1 : S) ⊗ₜ[R] algebraMap S A s) =
      algebraMap K (K ⊗[S] A) (s ⊗ₜ[R] (1 : S)) := by
    rw [AlgEquiv.symm_apply_eq, normalizeLeftOverlap_algebraMap_tmul]
  unfold normalizedOverlapTransition
  rw [AlgEquiv.trans_apply, hs, AlgEquiv.trans_apply, he, normalizeRightOverlap_algebraMap_tmul,
    map_one]

/-- Preservation of the original degree by the actual overlap comparison
becomes preservation of that same degree in normalized descent coordinates. -/
theorem normalizedOverlapTransition_mem_baseChange
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A)) (L : Submodule S A)
    (hL : ∀ x : K ⊗[S] A, e x ∈ L.baseChange K₂ ↔ x ∈ L.baseChange K) (x : S ⊗[R] A) :
    normalizedOverlapTransition e x ∈ (L.restrictScalars R).baseChange S ↔
      x ∈ (L.restrictScalars R).baseChange S := by
  unfold normalizedOverlapTransition
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, normalizeRightOverlap_mem_baseChange, hL,
    ← normalizeLeftOverlap_mem_baseChange L ((E).symm x), AlgEquiv.apply_symm_apply]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
