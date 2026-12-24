import Papers.WP.Proof.AlgebraicGeometry.ActualGaussValuationChart
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! A connected étale affine over an integrally closed domain is normal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open Polynomial TensorProduct
open scoped nonZeroDivisors

namespace Normal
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


private theorem trivial_idempotent (A : Type) [CommRing A] [PreconnectedSpace (PrimeSpectrum A)]
    (e : A) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hc : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e,he,rfl⟩
  rcases isClopen_iff.mp hc with h|h
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
    rw [PrimeSpectrum.basicOpen_zero]
    exact SetLike.ext' h
  right
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
  rw [PrimeSpectrum.basicOpen_one]
  exact SetLike.ext' h

private theorem field_of_connected (A L : Type)
    [CommRing A] [Nontrivial A] [PreconnectedSpace (PrimeSpectrum A)]
    [CommRing L] [Algebra A L] [IsIntegrallyClosedIn A L]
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
  have hae : IsIdempotentElem a := by
    change a * a = a
    apply hi
    rw [map_mul,ha]
    exact he
  have hunit : IsUnit a := by
    rcases trivial_idempotent A a hae with rfl | rfl
    · rw [map_zero] at ha
      rw [← ha,sub_zero,mul_one] at hz
      exact False.elim (hx hz)
    exact isUnit_one
  have hxy : IsUnit (x * y) := ha ▸ hunit.map (algebraMap A L)
  exact (isUnit_of_mul_isUnit_left hxy).exists_right_inv


variable (D B : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [CommRing B]
    [Nontrivial B] [Algebra D B] [Algebra.Etale D B] [PreconnectedSpace (PrimeSpectrum B)]

set_option maxHeartbeats 1000000 in
-- Localize the actual étale algebra at the generic point of its base.
include D in
theorem etale_normal : IsDomain B ∧ IsIntegrallyClosed B := by
  let K := FractionRing D
  let L := B ⊗[D] K
  let : IsIntegrallyClosedIn D K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := D) K).mp inferInstance
  let : IsIntegrallyClosedIn B L :=
    closedAfterScalar TensorProduct.toIntegralClosure_bijective_of_smooth.surjective
  let M := Algebra.algebraMapSubmonoid B D⁰
  let : IsLocalization M L := IsLocalization.tensor K D⁰
  let : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_isLocalization L M
  let : Algebra.FormallyUnramified B L := Algebra.FormallyUnramified.of_isLocalization M
  let : Algebra.EssFiniteType D L := Algebra.EssFiniteType.comp D B L
  let : Algebra.FormallyUnramified D L := Algebra.FormallyUnramified.comp D B L
  let : Algebra K L := Algebra.TensorProduct.rightAlgebra
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars D K L
  let : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp D K L
  let : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  let : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field K L
  let : IsArtinianRing L := isArtinian_of_tower K inferInstance
  let : Field L := (field_of_connected B L).toField
  have hi := ((isIntegrallyClosedIn_iff (R := B) (A := L)).mp inferInstance).1
  let : IsDomain B := Function.Injective.isDomain (algebraMap B L) hi
  let : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr hi
  let : IsFractionRing B L := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨⟨b,t⟩,ht⟩ := IsLocalization.surj M x
    exact ⟨b,t,(eq_div_iff (IsLocalization.map_units L t).ne_zero).mpr ht⟩
  exact ⟨inferInstance, (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := B) L).mpr
    inferInstance⟩

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
