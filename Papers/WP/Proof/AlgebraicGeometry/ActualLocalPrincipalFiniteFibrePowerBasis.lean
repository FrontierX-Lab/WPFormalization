import Papers.WP.Proof.AlgebraicGeometry.ActualCurvilinearArtinianPowerBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualArtinianCurvilinearPresentation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The actual principal maximal ideals on the local factors of a finite
algebra give a single polynomial generator for the original finite algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial IsLocalRing

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [IsAlgClosed K]
  [CommRing B] [Algebra K B] [Module.Finite K B] [IsArtinianRing B]

set_option maxHeartbeats 1550000 in
-- Preserve the actual power quotient map and the remaining local parameter.
/-- An original maximal-ideal power factor of a genuine Artinian algebra
is a truncated polynomial algebra when its actual local ring has a
principal maximal ideal. -/
theorem actualArtinianPowerFactor_truncated_of_localPrincipal
    (i : MaximalSpectrum B) (n : ℕ) (hn : 0 < n)
    (h : (maximalIdeal (Localization.AtPrime i.asIdeal)).IsPrincipal) :
    ∃ d : ℕ, Nonempty (AdjoinRoot ((X : K[X]) ^ d) ≃ₐ[K] (B ⧸ i.asIdeal ^ n)) := by
  let m := i.asIdeal
  let : m.IsMaximal := i.isMaximal
  let A := Localization.AtPrime m
  let T := B ⧸ m ^ n
  let φ : B →+* T := Ideal.Quotient.mk _
  have hUnits (x : m.primeCompl) : IsUnit (φ x.val) :=
    Ideal.Quotient.isUnit_mk_pow_of_notMem m x.property
  let ρ : A →+* T := IsLocalization.lift hUnits
  have hρφ (x : B) : ρ (algebraMap B A x) = φ x := IsLocalization.lift_eq hUnits x
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hρ : Function.Surjective ρ := by
    intro a
    obtain ⟨x, rfl⟩ := hφ a
    exact ⟨algebraMap B A x, hρφ x⟩
  have hle : m ^ n ≤ m := Ideal.pow_le_self hn.ne'
  let : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top i.isMaximal.ne_top hle)
  let : IsLocalRing T := IsLocalRing.of_surjective' ρ hρ
  let : IsArtinianRing T := hφ.isArtinianRing
  let μ := B ⧸ m
  let : Field μ := Ideal.Quotient.field m
  let : Module.Finite K μ := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap
    Ideal.Quotient.mk_surjective
  let e : μ ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K μ)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := μ))).symm
  let ε : T →ₐ[K] K := e.toAlgHom.comp (Ideal.Quotient.factorₐ K hle)
  let := h
  obtain ⟨u, hu⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
  change maximalIdeal A = Ideal.span {u} at hu
  have hSpan : maximalIdeal T = Ideal.span {ρ u} := by
    rw [← map_maximalIdeal_of_surjective ρ hρ, hu, Ideal.map_span, Set.image_singleton]
  have hSurj : Function.Surjective ε := fun c =>
    ⟨algebraMap K T c, by simp⟩
  have hKer : RingHom.ker ε.toRingHom = maximalIdeal T :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε.toRingHom hSurj)
  obtain ⟨d, E, -, -⟩ := actualArtinianLocalTruncatedPolynomialEquiv ε (ρ u) (hKer.trans hSpan)
  exact ⟨d, ⟨E⟩⟩

/-- The actual finite algebra admits a power basis if each of its original
local stalks has a principal maximal ideal. -/
theorem actualFiniteArtinianPowerBasis_of_localPrincipal [CharZero K]
    (h : ∀ i : MaximalSpectrum B, (maximalIdeal (Localization.AtPrime i.asIdeal)).IsPrincipal) :
    Nonempty (PowerBasis K B) :=
  actualCurvilinearArtinianPowerBasis fun n hn i =>
    actualArtinianPowerFactor_truncated_of_localPrincipal i n hn (h i)

end WP.AlgebraicGeometry
