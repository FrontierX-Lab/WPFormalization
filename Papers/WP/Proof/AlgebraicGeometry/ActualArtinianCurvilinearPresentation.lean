import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An original finite local residue algebra of embedding dimension one
is the actual truncated polynomial algebra at its chosen parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

set_option maxHeartbeats 750000 in
-- Repeatedly expand the literal values of the original residue evaluation.
/-- A nilpotent principal parameter generates the original algebra over
its residue field when that field is the given ground. -/
theorem actualAeval_surjective_of_nilpotent_residue_parameter
    (ε : A →ₐ[K] K) (t : A) (ht : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hnil : IsNilpotent t) : Function.Surjective (aeval (R := K) t) := by
  have hExp (d : ℕ) (a : A) : ∃ (p : K[X]) (b : A), a = aeval t p + t ^ d * b := by
    induction d generalizing a with
    | zero => exact ⟨0, a, by rw [map_zero, pow_zero, one_mul, zero_add]⟩
    | succ d ih =>
      obtain ⟨p, b, hb⟩ := ih a
      let c := ε b
      have h : b - algebraMap K A c ∈ Ideal.span {t} := by
        rw [← ht]
        change ε (b - algebraMap K A c) = 0
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
      have hb₀ : b = algebraMap K A c + t * u :=
        (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
      refine ⟨p + X ^ d * C c, u, ?_⟩
      calc
        a = aeval t p + t ^ d * b := hb
        _ = aeval t p + t ^ d * (algebraMap K A c + t * u) := by rw [hb₀]
        _ = _ := by rw [map_add, map_mul, aeval_X_pow, aeval_C, mul_add, pow_succ, mul_assoc,
                        add_assoc]
  obtain ⟨d, hd⟩ := hnil
  intro a
  obtain ⟨p, b, hb⟩ := hExp d a
  refine ⟨p, ?_⟩
  rwa [hd, zero_mul, add_zero, eq_comm] at hb

set_option maxHeartbeats 800000 in
-- The polynomial quotient and residue coefficient use the original algebra generator.
/-- The true local residue algebra with a nilpotent principal parameter
is the literal truncated polynomial algebra, with the same generator. -/
theorem actualTruncatedPolynomialEquiv_of_nilpotent_residue_parameter [Nontrivial A]
    (ε : A →ₐ[K] K) (t : A) (ht : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hnil : IsNilpotent t) :
    ∃ (d : ℕ) (e : AdjoinRoot ((X : K[X]) ^ d) ≃ₐ[K] A), 0 < d ∧
      e (AdjoinRoot.root ((X : K[X]) ^ d)) = t := by
  have hSurj := actualAeval_surjective_of_nilpotent_residue_parameter ε t ht hnil
  obtain ⟨n, hn⟩ := hnil
  have hVan : aeval t ((X : K[X]) ^ n) = 0 := (aeval_X_pow t).trans hn
  have hInt : IsIntegral K t := ⟨X ^ n, monic_X_pow n, hVan⟩
  have hDvd : minpoly K t ∣ X ^ n := minpoly.dvd K t hVan
  obtain ⟨d, _, hd⟩ := (dvd_prime_pow (prime_X (R := K)) n).mp hDvd
  have hp : minpoly K t = X ^ d :=
    eq_of_monic_of_associated (minpoly.monic hInt) (monic_X_pow d) hd
  have hdPos : 0 < d := by
    by_contra! h
    have hd₀ : d = 0 := Nat.eq_zero_of_le_zero h
    have h₁ : aeval t (1 : K[X]) = 0 := by
      rw [← pow_zero (X : K[X]), ← hd₀, ← hp]
      exact minpoly.aeval K t
    exact one_ne_zero ((map_one _).symm.trans h₁)
  have hKer : Ideal.span ({X ^ d} : Set K[X]) = RingHom.ker (aeval (R := K) t) := by
    ext f
    rw [← hp, Ideal.mem_span_singleton]
    change minpoly K t ∣ f ↔ aeval t f = 0
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, minpoly.aeval, zero_mul]
    · exact minpoly.dvd K t
  let e := (Ideal.quotientEquivAlgOfEq K hKer).trans (Ideal.quotientKerAlgEquivOfSurjective hSurj)
  refine ⟨d, e, hdPos, ?_⟩
  change Ideal.quotientKerAlgEquivOfSurjective hSurj
    (Ideal.quotientEquivAlgOfEq K hKer (Ideal.Quotient.mk _ X)) = t
  rw [Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hSurj X).trans (aeval_X t)

/-- A principal maximal ideal of an original Artinian field algebra
has an actual truncated-polynomial presentation at the chosen parameter. -/
theorem actualArtinianLocalTruncatedPolynomialEquiv [IsLocalRing A] [IsArtinianRing A]
    (ε : A →ₐ[K] K) (t : A) (ht : RingHom.ker ε.toRingHom = Ideal.span {t}) :
    ∃ (d : ℕ) (e : AdjoinRoot ((X : K[X]) ^ d) ≃ₐ[K] A), 0 < d ∧
      e (AdjoinRoot.root ((X : K[X]) ^ d)) = t := by
  apply actualTruncatedPolynomialEquiv_of_nilpotent_residue_parameter ε t ht
  have hKer : (RingHom.ker ε.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε.toRingHom
      (fun c => ⟨algebraMap K A c, by change ε (algebraMap K A c) = c; simp⟩)
  apply Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
  rw [← IsLocalRing.eq_maximalIdeal hKer, ht]
  exact Ideal.subset_span (Set.mem_singleton t)

end WP.AlgebraicGeometry
