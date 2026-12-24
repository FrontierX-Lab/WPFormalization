import Papers.WP.Proof.AlgebraicGeometry.ActualFlatQuasiFiniteTotalQuotient
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule

/-! The true total quotient of a reduced Noetherian affine ring is
Artinian. Hence its actual total quotient commutes with étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped nonZeroDivisors TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A : Type) [CommRing A] [IsNoetherianRing A] [IsReduced A]

omit [IsNoetherianRing A] in
private theorem exists_minimalPrime_of_not_regular (a : A) (ha : a ∉ A⁰) :
    ∃ p ∈ minimalPrimes A, a ∈ p := by
  rw [mem_nonZeroDivisors_iff_left] at ha
  push Not at ha
  obtain ⟨b, hab, hb⟩ := ha
  have hB : ∃ p ∈ minimalPrimes A, b ∉ p := by
    by_contra! h
    have hb' : b ∈ sInf (minimalPrimes A) := Ideal.mem_sInf.mpr h
    have hR : sInf (minimalPrimes A) = ⊥ := by
      rw [show minimalPrimes A = (⊥ : Ideal A).minimalPrimes from rfl, Ideal.sInf_minimalPrimes]
      exact (nilradical_eq_bot_iff.mpr ‹IsReduced A›)
    exact hb (Ideal.mem_bot.mp (hR ▸ hb'))
  obtain ⟨p, hp, hbP⟩ := hB
  exact ⟨p, hp, (hp.isPrime.mem_or_mem (hab.symm ▸ p.zero_mem)).resolve_right hbP⟩

set_option maxHeartbeats 1000000 in
-- Prime avoidance in the original ring forces every prime of the true total quotient to be minimal below it.
private theorem totalQuotient_prime_under_isMinimal
    (Q : Type) [CommRing Q] [Algebra A Q] [IsFractionRing A Q] (P : Ideal Q) [P.IsPrime] :
    IsMinimalPrime (P.under A) := by
  let p := P.under A
  let _ : p.IsPrime := Ideal.comap_isPrime (algebraMap A Q) P
  have hSub : (p : Set A) ⊆ ⋃ I ∈ minimalPrimes A, (I : Set A) := by
    intro a ha
    have hn : a ∉ A⁰ := by
      intro h
      exact ‹P.IsPrime›.ne_top
        (P.eq_top_of_isUnit_mem ha (IsLocalization.map_units Q (⟨a, h⟩ : A⁰)))
    obtain ⟨q, hq, haq⟩ := exists_minimalPrime_of_not_regular A a hn
    exact Set.mem_iUnion₂.mpr ⟨q, hq, haq⟩
  obtain ⟨q, hq, hpq⟩ :=
    (Ideal.subset_union_prime_finite (f := id) (minimalPrimes.finite_of_isNoetherianRing A)
      ⊥ ⊥ (fun I hi _ _ ↦ hi.isPrime)).mp hSub
  have hqp : q ≤ p := hq.2 ⟨inferInstance, bot_le⟩ hpq
  have hEq : p = q := hpq.antisymm hqp
  change IsMinimalPrime p
  rw [hEq]
  exact hq

set_option maxHeartbeats 1400000 in
-- The original primes under any two comparable total-quotient primes are both minimal.
/-- A reduced Noetherian ring's actual total quotient ring is Artinian. -/
theorem actualReducedNoetherian_totalQuotient_isArtinian
    (Q : Type) [CommRing Q] [Algebra A Q] [IsFractionRing A Q] : IsArtinianRing Q := by
  let _ : IsNoetherianRing Q := IsLocalization.isNoetherianRing A⁰ Q inferInstance
  let _ : Ring.KrullDimLE 0 Q := Ring.KrullDimLE.mk₀ (fun P hP ↦ by
    let _ : P.IsPrime := hP
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    let _ : M.IsPrime := hM.isPrime
    have hMin := totalQuotient_prime_under_isMinimal A Q M
    have hLe : P.under A ≤ M.under A := Ideal.comap_mono hPM
    have hOpp : M.under A ≤ P.under A :=
      hMin.2 ⟨Ideal.comap_isPrime (algebraMap A Q) P, bot_le⟩ hLe
    have hEq : P.under A = M.under A := hLe.antisymm hOpp
    have hPM' : P = M := by
      rw [← IsLocalization.map_under A⁰ Q P, ← IsLocalization.map_under A⁰ Q M, hEq]
    exact hPM'.symm ▸ hM)
  exact isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩

/-- On any actual affine étale chart over a reduced Noetherian affine
base, the literal tensor extension of its total quotient ring is the
chart's own total quotient ring. -/
theorem actualEtaleReducedNoetherian_totalQuotient_isFractionRing
    (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T] :
    IsFractionRing T (T ⊗[A] FractionRing A) := by
  let _ : IsArtinianRing (FractionRing A) := actualReducedNoetherian_totalQuotient_isArtinian A _
  exact actualFlatQuasiFinite_totalQuotient_isFractionRing A T (FractionRing A)

end WP.AlgebraicGeometry.MarkedCurves
