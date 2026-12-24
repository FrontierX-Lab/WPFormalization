import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The actual quotient marking line remains a line on any flat affine restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (I : Ideal R)

private abbrev D := Module.Dual R I
private abbrev Q := IdealDualCoefficientCokernel I

private def lineReadingOverOriginal (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) : D I →ₗ[R] R ⧸ I where
  toFun x := e (idealDualCanonicalQuotient I x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [LinearMap.map_smulₛₗ, map_smul]
    rfl

private theorem lineReadingOverOriginal_exact (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) :
    Function.Exact (idealDualCoefficientInclusion I) (lineReadingOverOriginal I e) := by
  intro x
  change e (Submodule.Quotient.mk x) = 0 ↔ x ∈ LinearMap.range (idealDualCoefficientInclusion I)
  rw [← map_zero e, e.injective.eq_iff, Submodule.Quotient.mk_eq_zero]

variable (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] [Module.FinitePresentation R I]

private abbrev J := I.map (algebraMap R S)

private def quotientTensorIso : S ⊗[R] (R ⧸ I) ≃ₐ[S] S ⧸ J I S := by
  let e := Algebra.TensorProduct.rid R S S
  refine (Algebra.TensorProduct.tensorQuotientEquiv S R S I).trans (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (algebraMap R S) = (I.map
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)).toRingHom).map e.toRingHom
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro r
  change algebraMap R S r = e ((1 : S) ⊗ₜ[R] r)
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

private theorem coefficientInclusion_tensor (z : S ⊗[R] R) :
    flatIdealDualBaseChange I ((idealDualCoefficientInclusion I).baseChange S z) =
      idealDualCoefficientInclusion (J I S) (Algebra.TensorProduct.rid R S S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s r =>
    rw [LinearMap.baseChange_tmul, flatIdealDualBaseChange_coefficientInclusion,
      Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm s]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- A trivialization of the actual canonical marking line restricts to one on
the true quotient ring after flat affine base change. -/
def idealDualCanonicalLineFlat
    (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) :
    IdealDualCoefficientCokernel (J I S) ≃ₗ[S ⧸ J I S] S ⧸ J I S := by
  let d := flatIdealDualBaseChange (S := S) I
  let a := (idealDualCoefficientInclusion I).baseChange S
  let b := (lineReadingOverOriginal I e).baseChange S
  let q := quotientTensorIso I S
  let g : Module.Dual S (J I S) →ₗ[S] S ⧸ J I S := q.toLinearMap.comp (b.comp d.symm.toLinearMap)
  have hex : Function.Exact a b :=
    Module.Flat.lTensor_exact S (lineReadingOverOriginal_exact I e)
  have hg : Function.Surjective g := by
    have hb : Function.Surjective b := LinearMap.baseChange_surjective S
      (e.surjective.comp (idealDualCanonicalQuotient_surjective I))
    exact q.surjective.comp (hb.comp d.symm.surjective)
  have hker : LinearMap.ker g = LinearMap.range (idealDualCoefficientInclusion (J I S)) := by
    ext x
    change q (b (d.symm x)) = 0 ↔ x ∈ Set.range (idealDualCoefficientInclusion (J I S))
    rw [← map_zero q, q.injective.eq_iff, hex]
    constructor
    · rintro ⟨z, hz⟩
      have ht := coefficientInclusion_tensor I S z
      change d (a z) = _ at ht
      rw [hz, d.apply_symm_apply] at ht
      exact ⟨Algebra.TensorProduct.rid R S S z, ht.symm⟩
    · rintro ⟨s, hs⟩
      let z := (Algebra.TensorProduct.rid R S S).symm s
      refine ⟨z, d.injective ?_⟩
      have ht := coefficientInclusion_tensor I S z
      change d (a z) = idealDualCoefficientInclusion (J I S) (Algebra.TensorProduct.rid R S S z) at ht
      rw [show Algebra.TensorProduct.rid R S S z = s from (Algebra.TensorProduct.rid R S S).apply_symm_apply s,
        hs] at ht
      exact ht.trans (d.apply_symm_apply x).symm
  let E : IdealDualCoefficientCokernel (J I S) ≃ₗ[S] S ⧸ J I S :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)
  refine { E.toAddEquiv with map_smul' := ?_ }
  intro r x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  change E (Ideal.Quotient.mk (J I S) s • x) = (Ideal.Quotient.mk (J I S) s) • E x
  have h : Ideal.Quotient.mk (J I S) s • x = s • x :=
    idealDualCoefficientCokernel_quotient_smul (J I S) s x
  rw [h]
  exact E.map_smul s x

/-- The actual coefficient cokernel commutes with flat scalar change before
the target is regarded as a module over the marking quotient ring. -/
def idealDualCanonicalCokernelTensor :
    S ⊗[R] Q I ≃ₗ[S] IdealDualCoefficientCokernel (J I S) := by
  let P := (idealDualCoefficientInclusion I).range
  let P' := (idealDualCoefficientInclusion (J I S)).range
  let a := (idealDualCoefficientInclusion I).baseChange S
  let T : Submodule S (S ⊗[R] D I) :=
    LinearMap.range (AlgebraTensorModule.lTensor (R := R) S S P.subtype)
  let b : S ⊗[R] Q I ≃ₗ[S] (S ⊗[R] D I) ⧸ T :=
    AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S P
  let d := flatIdealDualBaseChange (S := S) I
  have hT : T = LinearMap.range a := by
    ext x
    change x ∈ LinearMap.range (P.subtype.lTensor S) ↔
      x ∈ LinearMap.range ((idealDualCoefficientInclusion I).lTensor S)
    rw [LinearMap.lTensor_range (g := idealDualCoefficientInclusion I) S]
  have h : T.map d.toLinearMap = P' := by
    rw [hT, ← LinearMap.range_comp]
    ext x
    change x ∈ Set.range (d ∘ a) ↔ x ∈ Set.range (idealDualCoefficientInclusion (J I S))
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Algebra.TensorProduct.rid R S S z, (coefficientInclusion_tensor I S z).symm⟩
    · rintro ⟨s, rfl⟩
      let t := (Algebra.TensorProduct.rid R S S).symm s
      refine ⟨t, ?_⟩
      have hh := coefficientInclusion_tensor I S t
      change d (a t) = _ at hh
      rwa [(Algebra.TensorProduct.rid R S S).apply_symm_apply s] at hh
  exact b.trans (Submodule.Quotient.equiv T P' d h)

/-- The flat comparison preserves the literal quotient of each tensor functional. -/
theorem idealDualCanonicalCokernelTensor_tmul (s : S) (F : D I) :
    idealDualCanonicalCokernelTensor I S (s ⊗ₜ[R] idealDualCanonicalQuotient I F) =
      idealDualCanonicalQuotient (J I S) (flatIdealDualBaseChange I (s ⊗ₜ[R] F)) := by
  change idealDualCanonicalCokernelTensor I S (s ⊗ₜ[R] Submodule.Quotient.mk F) =
    Submodule.Quotient.mk (flatIdealDualBaseChange I (s ⊗ₜ[R] F))
  rfl

end WP.AlgebraicGeometry
