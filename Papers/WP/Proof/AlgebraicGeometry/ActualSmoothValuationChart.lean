import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Relative integral closure in the geometric chart at a smooth point
of the special fibre over an arbitrary valuation ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem closedAfterScalar {V A K : Type} [CommRing V] [CommRing A] [CommRing K]
    [Algebra V A] [Algebra V K] [Module.Flat V A] [IsIntegrallyClosedIn V K]
    (h : Function.Surjective (TensorProduct.toIntegralClosure V A K)) :
    IsIntegrallyClosedIn A (A ⊗[V] K) := by
  have hV := ((isIntegrallyClosedIn_iff (R := V) (A := K)).mp inferInstance).1
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, ?_⟩
  · exact Algebra.TensorProduct.includeLeft_injective (S := V) (A := A) hV
  intro x hx
  obtain ⟨y, hy⟩ := h ⟨x, hx⟩
  have he : (TensorProduct.toIntegralClosure V A K y).val = x := congrArg Subtype.val hy
  rw [← he]
  change ∃ a, algebraMap A (A ⊗[V] K) a =
    Algebra.TensorProduct.map (AlgHom.id V A) (integralClosure V K).val y
  clear he hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | tmul a b =>
    obtain ⟨v, hv⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (show IsIntegral V (b : K) from b.property)
    refine ⟨v • a, ?_⟩
    change (v • a) ⊗ₜ[V] (1 : K) = a ⊗ₜ[V] (b : K)
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hv]

/-- A smooth affine algebra over the valuation ring, localized at any multiplicative
system, is relatively integrally closed in its genuine generic fibre. -/
theorem actualSmoothValuationChart_integrallyClosed
    {V A B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    [CommRing A] [Algebra V A] [Algebra.Smooth V A]
    [CommRing B] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    (M : Submonoid A) [IsLocalization M B] :
    IsIntegrallyClosedIn B (B ⊗[V] K) := by
  let : IsIntegrallyClosedIn V K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := V) K).mp
      (ValuationRing.integers V K).isIntegrallyClosed
  let : Module.Flat A B := IsLocalization.flat B M
  let : Module.Flat V B := Module.Flat.trans V A B
  apply closedAfterScalar
  exact (TensorProduct.toIntegralClosure_bijective_of_tower (S := A)
    TensorProduct.toIntegralClosure_bijective_of_smooth
    (TensorProduct.toIntegralClosure_bijective_of_isLocalization M)).surjective

/-- An Artinian reduced generic algebra of a relatively integrally closed local ring
has only one factor. Every nonzero element supplies an idempotent which must be one. -/
theorem actualLocalReducedArtinianGeneric_isField (A L : Type)
    [CommRing A] [IsLocalRing A] [CommRing L] [Algebra A L] [IsIntegrallyClosedIn A L]
    [IsReduced L] [IsArtinianRing L] : IsField L := by
  have hi := ((isIntegrallyClosedIn_iff (R := A) (A := L)).mp inferInstance).1
  refine ⟨⟨algebraMap A L 0, algebraMap A L 1, hi.ne zero_ne_one⟩, mul_comm, ?_⟩
  intro x hx
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : L)
  change x ^ (n + 1) * y = x ^ n * 1 at hy
  have hpow : x ^ n * (1 - x * y) = 0 := by
    rw [mul_sub, ← mul_assoc, ← pow_succ, hy, sub_self]
  have hz : x * (1 - x * y) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := n + 1)
    rw [mul_pow, pow_succ x, pow_succ' (1 - x * y), mul_mul_mul_comm, hpow, zero_mul]
  have he : x * y * (x * y) = x * y := by
    have hm : x * (x * y) = x := by rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hz
    rw [mul_right_comm, hm]
  have hint : IsIntegral A (x * y) := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self 1)
    · change aeval (x * y) (X ^ 2 - X : A[X]) = 0
      rw [map_sub, map_pow, aeval_X, sq, he, sub_self]
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  have hunit : IsUnit a := by
    by_contra h
    have h' := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits a h).map (algebraMap A L)
    rw [map_sub, map_one, ha] at h'
    obtain ⟨b, hb⟩ := h'.exists_right_inv
    exact hx (by rw [← mul_one x, ← hb, ← mul_assoc, hz, zero_mul])
  have hxy : IsUnit (x * y) := ha ▸ hunit.map (algebraMap A L)
  exact (isUnit_of_mul_isUnit_left hxy).exists_right_inv

end WP.AlgebraicGeometry.MarkedCurves
