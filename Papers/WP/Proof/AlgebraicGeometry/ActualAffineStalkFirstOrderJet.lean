import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! An actual first-order rational stalk parameter can be represented by
an original affine coefficient vanishing at that same point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open IsLocalRing

namespace WP.AlgebraicGeometry

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

private abbrev m (ε : R →ₐ[K] K) := RingHom.ker ε.toRingHom
local instance (ε : R →ₐ[K] K) : (m ε).IsPrime := RingHom.ker_isPrime ε.toRingHom

set_option maxHeartbeats 780000 in
-- The invertible denominator is replaced by its actual ground residue modulo the maximal ideal.
/-- Every genuine first-order stalk jet vanishing at an affine rational
point lifts to a coefficient vanishing at that same original point. -/
theorem actualAffineCoeff_exists_eq_stalkJet (ε : R →ₐ[K] K)
    (a : Localization.AtPrime (m ε)) (ha : a ∈ maximalIdeal (Localization.AtPrime (m ε))) :
    ∃ b : R, b ∈ m ε ∧ algebraMap R (Localization.AtPrime (m ε)) b - a ∈
      maximalIdeal (Localization.AtPrime (m ε)) ^ 2 := by
  let A := Localization.AtPrime (m ε)
  let f := algebraMap R A
  obtain ⟨⟨r,s⟩,hrs⟩ := IsLocalization.surj (m ε).primeCompl a
  change a * f s = f r at hrs
  have hr : r ∈ m ε :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A (m ε) r).mp
      (hrs ▸ Ideal.mul_mem_right _ _ ha)
  let c := ε s
  have hc : c ≠ 0 := s.property
  let b := algebraMap K R c⁻¹ * r
  refine ⟨b, Ideal.mul_mem_left _ _ hr, ?_⟩
  have hs : s.val - algebraMap K R c ∈ m ε := by
    change ε (s.val - algebraMap K R c) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_self _
  have hsA : f (s.val - algebraMap K R c) ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A (m ε) _).mpr hs
  have hInv : f (algebraMap K R c⁻¹) * f (algebraMap K R c) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
  have hDiff : f b - a = f (algebraMap K R c⁻¹) * (a * f (s.val - algebraMap K R c)) := by
    change f (algebraMap K R c⁻¹ * r) - a = _
    rw [map_mul, ← hrs, map_sub, mul_sub, mul_sub]
    have h : f (algebraMap K R c⁻¹) * (a * f (algebraMap K R c)) = a := by
      rw [mul_left_comm, hInv, mul_one]
    rw [h]
  change f b - a ∈ maximalIdeal A ^ 2
  rw [hDiff, pow_two]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha hsA)

/-- The exact affine second-order congruence remains a second-order
congruence after genuine localization at the rational point. -/
theorem actualAffineCoeff_stalk_preserves_jet (ε : R →ₐ[K] K) {a b : R}
    (h : a - b ∈ m ε ^ 2) :
    algebraMap R (Localization.AtPrime (m ε)) a -
      algebraMap R (Localization.AtPrime (m ε)) b ∈
        maximalIdeal (Localization.AtPrime (m ε)) ^ 2 := by
  let A := Localization.AtPrime (m ε)
  change algebraMap R A a - algebraMap R A b ∈ maximalIdeal A ^ 2
  have hMax : (m ε).map (algebraMap R A) = maximalIdeal A :=
    Localization.AtPrime.map_eq_maximalIdeal
  rw [← map_sub, ← hMax, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

end WP.AlgebraicGeometry
