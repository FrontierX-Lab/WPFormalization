import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffinePointsOfIdempotentMaximalIdeals
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The absence of nonconstant first-order lifts at actual rational
points forces a finite-type affine scheme over an algebraically closed
field to have finitely many field-valued points. -/

noncomputable section
set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]

private abbrev augmentation (p : A →ₐ[K] K) := RingHom.ker p.toRingHom

private def augmentationComponent (p : A →ₐ[K] K) : A →ₗ[K] augmentation p where
  toFun a := ⟨a - algebraMap K A (p a), RingHom.mem_ker.mpr (by simp)⟩
  map_add' a b := by
    apply Subtype.ext
    change a + b - algebraMap K A (p (a + b)) =
      (a - algebraMap K A (p a)) + (b - algebraMap K A (p b))
    rw [map_add, map_add]
    abel
  map_smul' r a := by
    apply Subtype.ext
    change r • a - algebraMap K A (p (r • a)) = r • (a - algebraMap K A (p a))
    rw [map_smul, smul_sub]
    simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self, RingHom.id_apply]

private def cotangentComponent (p : A →ₐ[K] K) : A →ₗ[K] (augmentation p).Cotangent :=
  ((augmentation p).toCotangent.restrictScalars K).comp (augmentationComponent p)

private theorem cotangentComponent_of_mem (p : A →ₐ[K] K) (a : augmentation p) :
    cotangentComponent p a = (augmentation p).toCotangent a := by
  have ha : p a = 0 := RingHom.mem_ker.mp a.2
  have h : augmentationComponent p a = a := by
    apply Subtype.ext
    change (a : A) - algebraMap K A (p a) = a
    simp [ha]
  change (augmentation p).toCotangent (augmentationComponent p a) = _
  rw [h]

private theorem cotangentComponent_base (p : A →ₐ[K] K) (r : K) :
    cotangentComponent p (algebraMap K A r) = 0 := by
  change (augmentation p).toCotangent (augmentationComponent p (algebraMap K A r)) = 0
  rw [Ideal.toCotangent_eq_zero]
  change algebraMap K A r - algebraMap K A (p (algebraMap K A r)) ∈ (augmentation p) ^ 2
  simp

private theorem cotangentComponent_mul (p : A →ₐ[K] K) (a b : A) :
    cotangentComponent p (a * b) =
      p a • cotangentComponent p b + p b • cotangentComponent p a := by
  let I := augmentation p
  let t := I.toCotangent.restrictScalars K
  let c := augmentationComponent p
  change t (c (a * b)) = p a • t (c b) + p b • t (c a)
  rw [← t.map_smul, ← t.map_smul, ← t.map_add]
  change I.toCotangent (c (a * b)) = I.toCotangent (p a • c b + p b • c a)
  refine I.toCotangent_eq.mpr ?_
  change (a * b - algebraMap K A (p (a * b))) -
    (p a • (b - algebraMap K A (p b)) + p b • (a - algebraMap K A (p a))) ∈ I ^ 2
  rw [pow_two]
  have h : (a * b - algebraMap K A (p (a * b))) -
      (p a • (b - algebraMap K A (p b)) + p b • (a - algebraMap K A (p a))) =
      (a - algebraMap K A (p a)) * (b - algebraMap K A (p b)) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [h]
  exact Ideal.mul_mem_mul (c a).2 (c b).2

private def tangentOfCotangent (p : A →ₐ[K] K) (φ : Module.Dual K (augmentation p).Cotangent) :
    A →ₐ[K] K[ε] where
  toFun a := (p a, φ (cotangentComponent p a))
  map_zero' := TrivSqZeroExt.ext (map_zero p) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one p) (by
    change φ (cotangentComponent p 1) = 0
    simpa using congrArg φ (cotangentComponent_base p (1 : K)))
  map_add' a b := TrivSqZeroExt.ext (map_add p a b) (by
    change φ (cotangentComponent p (a + b)) =
      φ (cotangentComponent p a) + φ (cotangentComponent p b)
    rw [map_add, map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul p a b) (by
    change φ (cotangentComponent p (a * b)) =
      p a * φ (cotangentComponent p b) + φ (cotangentComponent p a) * p b
    rw [cotangentComponent_mul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    rw [mul_comm (p b)])
  commutes' r := TrivSqZeroExt.ext (p.commutes r) (by
    change φ (cotangentComponent p (algebraMap K A r)) = 0
    simp only [cotangentComponent_base, map_zero])

private theorem augmentation_idempotent_of_zeroTangents (p : A →ₐ[K] K)
    (h : ∀ x : A →ₐ[K] K[ε], (∀ a, (x a).fst = p a) →
      x = (Algebra.ofId K K[ε]).comp p) : IsIdempotentElem (augmentation p) := by
  apply (Ideal.cotangent_subsingleton_iff _).mp
  rw [subsingleton_iff_forall_eq 0]
  intro z
  apply (Module.forall_dual_apply_eq_zero_iff K z).mp
  intro φ
  obtain ⟨a, rfl⟩ := (augmentation p).toCotangent_surjective z
  have ht := h (tangentOfCotangent p φ) (fun _ => rfl)
  have hs := congrArg (fun f : A →ₐ[K] K[ε] => (f a).snd) ht
  change φ (cotangentComponent p a) = 0 at hs
  rwa [cotangentComponent_of_mem] at hs

/-- If every first-order lift at every actual field-valued point is
constant, the affine set of field-valued points is finite. -/
theorem finite_actualAffineFieldPoints_of_zeroTangents [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : ∀ (p : A →ₐ[K] K) (x : A →ₐ[K] K[ε]), (∀ a, (x a).fst = p a) →
      x = (Algebra.ofId K K[ε]).comp p) : Finite (A →ₐ[K] K) := by
  apply finite_actualAffineFieldPoints_of_idempotentMaximalIdeals
  intro m hm
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let v : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  let p := v.comp (Ideal.Quotient.mkₐ K m)
  have hp : augmentation p = m := by
    change RingHom.ker (v.toRingHom.comp (Ideal.Quotient.mk m)) = m
    rw [RingHom.ker_comp_of_injective _ v.injective, Ideal.mk_ker]
  have hIdem := augmentation_idempotent_of_zeroTangents p (h p)
  rwa [hp] at hIdem

/-- With the actual natural translations of an affine group functor,
first-order rigidity at the identity already gives finitely many points. -/
theorem finite_actualAffineFieldPoints_of_identityTangent [IsAlgClosed K]
    [Algebra.FiniteType K A] (e : A →ₐ[K] K)
    (translate : ∀ (_ : A →ₐ[K] K) (B : Type u) [CommRing B] [Algebra K B],
      (A →ₐ[K] B) ≃ (A →ₐ[K] B))
    (hn : ∀ (p : A →ₐ[K] K) (B C : Type u) [CommRing B] [CommRing C]
      [Algebra K B] [Algebra K C] (r : B →ₐ[K] C) (x : A →ₐ[K] B),
      r.comp (translate p B x) = translate p C (r.comp x))
    (he : ∀ p, translate p K e = p)
    (ht : ∀ x : A →ₐ[K] K[ε], (∀ a, (x a).fst = e a) →
      x = (Algebra.ofId K K[ε]).comp e) : Finite (A →ₐ[K] K) := by
  apply finite_actualAffineFieldPoints_of_zeroTangents
  intro p x hx
  let y := (translate p K[ε]).symm x
  let r := fstHom K K K
  let j := Algebra.ofId K K[ε]
  have hy : translate p K[ε] y = x := (translate p K[ε]).apply_symm_apply x
  have hx' : r.comp x = p := AlgHom.ext hx
  have hy' : r.comp y = e := (translate p K).injective (by
    rw [← hn p K[ε] K r y, hy, hx', he])
  have hyConst : y = j.comp e := ht y fun a => DFunLike.congr_fun hy' a
  calc
    x = translate p K[ε] y := hy.symm
    _ = translate p K[ε] (j.comp e) := congrArg (translate p K[ε]) hyConst
    _ = j.comp (translate p K e) := (hn p K K[ε] j e).symm
    _ = j.comp p := congrArg j.comp (he p)

end WP.AlgebraicGeometry.MarkedCurves
