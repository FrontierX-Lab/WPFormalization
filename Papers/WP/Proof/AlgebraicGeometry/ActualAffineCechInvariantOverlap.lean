import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition
import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent

/-! Both original affine overlap legs induce the same map on the
scalar extension of the actual invariant coefficient algebra. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

variable (D : Datum (R := R) (S := S) (A := A))

section Ground

variable (K : Type) [CommRing K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]

/-- The literal inclusion of recovered invariant coefficients into an
original affine overlap, extended by its common ground ring. -/
def invariantOverlapMap : K ⊗[R] D.toDescent.invariant →ₐ[R] K ⊗[S] A :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : K →ₐ[S] K ⊗[S] A).restrictScalars R)
    (((Algebra.TensorProduct.includeRight : A →ₐ[S] K ⊗[S] A).restrictScalars R).comp
      D.toDescent.invariant.val)
    (fun _ _ => Commute.all _ _)

/-- The map keeps the original ground coefficient and includes the
invariant section as the original section. -/
theorem invariantOverlapMap_tmul (k : K) (b : D.toDescent.invariant) :
    invariantOverlapMap D K (k ⊗ₜ[R] b) = k ⊗ₜ[S] (b : A) := by
  rw [invariantOverlapMap, Algebra.TensorProduct.lift_tmul]
  change (k ⊗ₜ[S] (1 : A)) * ((1 : K) ⊗ₜ[S] (b : A)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable [Module.Flat R S]

/-- Actual invariant algebra recovery on an overlap can be computed
by the original affine recovery followed by scalar extension. -/
def invariantOverlapEquiv : K ⊗[R] D.toDescent.invariant ≃ₐ[R] K ⊗[S] A :=
  let c := (Algebra.TensorProduct.cancelBaseChange R S K K D.toDescent.invariant).symm
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[S] K) D.toDescent.effective
  (c.restrictScalars R).trans (e.restrictScalars R)

/-- The literal tensor map into an overlap is the extended original
flat recovery equivalence. -/
theorem invariantOverlapEquiv_toAlgHom :
    (invariantOverlapEquiv D K).toAlgHom = invariantOverlapMap D K := by
  have h (k : K) (b : D.toDescent.invariant) :
      invariantOverlapEquiv D K (k ⊗ₜ[R] b) = k ⊗ₜ[S] (b : A) := by
    simp only [invariantOverlapEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      AffineAlgebraDescentDatum.effective_tmul, one_smul]
    rfl
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro k
    change invariantOverlapEquiv D K (k ⊗ₜ[R] 1) = invariantOverlapMap D K (k ⊗ₜ[R] 1)
    exact (h k 1).trans (invariantOverlapMap_tmul D K k 1).symm
  · apply AlgHom.ext
    intro b
    change invariantOverlapEquiv D K (1 ⊗ₜ[R] b) = invariantOverlapMap D K (1 ⊗ₜ[R] b)
    exact (h 1 b).trans (invariantOverlapMap_tmul D K 1 b).symm

end Ground

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S

/-- An invariant section stays the same after transport through the
original pair comparison, before normalization of either leg. -/
theorem overlapComparison_preserves_invariant
    (comparison : (Pair ⊗[S] A) ≃ₐ[R] (Pair₂ ⊗[S] A))
    (hD : D.transition = normalizedOverlapTransition comparison) (b : D.toDescent.invariant) :
    comparison ((1 : Pair) ⊗ₜ[S] (b : A)) = (1 : Pair₂) ⊗ₜ[S] (b : A) := by
  let E := normalizeLeftOverlap (R := R) (S := S) (A := A)
  let E₂ := normalizeRightOverlap (R := R) (S := S) (A := A)
  let z := (1 : S) ⊗ₜ[R] (b : A)
  have h : D.transition z = z := b.property
  have hT : normalizedOverlapTransition comparison z = z :=
    (DFunLike.congr_fun hD z).symm.trans h
  change E₂ (comparison (E.symm z)) = z at hT
  have hl : E.symm z = (1 : Pair) ⊗ₜ[S] (b : A) :=
    normalizeLeftOverlap_symm_tmul (1 : S) (b : A)
  have hr : E₂ ((1 : Pair₂) ⊗ₜ[S] (b : A)) = z := by
    change E₂ ((show Pair₂ from (1 : S) ⊗ₜ[R] (1 : S)) ⊗ₜ[S] (b : A)) = z
    rw [show E₂ = normalizeRightOverlap (R := R) (S := S) (A := A) from rfl,
      normalizeRightOverlap_tmul, one_smul]
  exact E₂.injective ((congrArg (fun x => E₂ (comparison x)) hl.symm).trans (hT.trans hr.symm))

/-- The original pair transition intertwines the two extensions of the
actual invariant algebra into the original overlapping coefficient rings. -/
theorem overlapComparison_comp_invariantOverlapMap
    (comparison : (Pair ⊗[S] A) ≃ₐ[R] (Pair₂ ⊗[S] A))
    (hD : D.transition = normalizedOverlapTransition comparison)
    (he : ∀ k : Pair, comparison (algebraMap Pair (Pair ⊗[S] A) k) =
      algebraMap Pair₂ (Pair₂ ⊗[S] A) (show Pair₂ from k)) :
    comparison.toAlgHom.comp (invariantOverlapMap D Pair) = invariantOverlapMap D Pair₂ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro k
    change comparison (invariantOverlapMap D Pair (k ⊗ₜ[R] 1)) =
      invariantOverlapMap D Pair₂ ((show Pair₂ from k) ⊗ₜ[R] 1)
    rw [invariantOverlapMap_tmul, invariantOverlapMap_tmul]
    exact he k
  · apply AlgHom.ext
    intro b
    change comparison (invariantOverlapMap D Pair (1 ⊗ₜ[R] b)) =
      invariantOverlapMap D Pair₂ (1 ⊗ₜ[R] b)
    rw [invariantOverlapMap_tmul, invariantOverlapMap_tmul]
    exact overlapComparison_preserves_invariant D comparison hD b

end WP.AlgebraicGeometry.AffineDescent.AffineCech
