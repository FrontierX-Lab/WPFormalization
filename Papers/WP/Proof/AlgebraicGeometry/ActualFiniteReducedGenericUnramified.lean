import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Algebra.CharP.Algebra

/-! Generic unramifiedness for finite reduced algebras in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

variable {R A : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing A]
    [IsReduced A] [Algebra R A] [Module.Finite R A]

set_option maxHeartbeats 850000 in
-- The residue extension is finite separable, and the minimal local ring is a field.
theorem unramified_at_generic_prime (Q : Ideal A) [Q.IsPrime]
    [Q.LiesOver (⊥ : Ideal R)] : Algebra.IsUnramifiedAt R Q := by
  let p := (⊥ : Ideal R)
  let _ := Localization.AtPrime.algebraOfLiesOver p Q
  have hmin : Q ∈ minimalPrimes A := by
    refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
    intro P hP hPQ
    let : P.IsPrime := hP.1
    have h : P.under R = Q.under R := by
      apply le_antisymm (Ideal.comap_mono hPQ)
      change Q.under R ≤ P.under R
      rw [← Q.over_def (⊥ : Ideal R)]
      exact bot_le
    exact (Algebra.QuasiFinite.eq_of_le_of_under_eq P Q hPQ h).ge
  have hfield : IsField (Localization.AtPrime Q) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
      (IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes Q hmin _)
  let : CharZero p.ResidueField :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R p.ResidueField)
  let _ : Module.Finite p.ResidueField Q.ResidueField := inferInstance
  apply (Algebra.isUnramifiedAt_iff_map_eq R p Q).mpr
  exact ⟨inferInstance, Ideal.map_bot.trans (isField_iff_maximalIdeal_eq.mp hfield).symm⟩

/-- One nonzero base denominator avoids every branch value over an affine domain. -/
theorem exists_unramified_away (R A : Type) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsReduced A] [Algebra R A] [Module.Finite R A] :
    ∃ r : R, r ≠ 0 ∧ Algebra.FormallyUnramified R
      (Localization.Away (algebraMap R A r)) := by
  let f := PrimeSpectrum.comap (algebraMap R A)
  let B := f '' (Algebra.unramifiedLocus R A)ᶜ
  have hb : IsClosed B :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap R A)
      (fun x => Algebra.IsIntegral.isIntegral x) _ Algebra.isOpen_unramifiedLocus.isClosed_compl
  let η : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have hη : η ∈ Bᶜ := by
    rintro ⟨x,hx,he⟩
    let : x.asIdeal.LiesOver (⊥ : Ideal R) :=
      ⟨congrArg PrimeSpectrum.asIdeal he.symm⟩
    exact hx (unramified_at_generic_prime (R := R) x.asIdeal)
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, h⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη hb.isOpen_compl
  refine ⟨r, hr, Algebra.basicOpen_subset_unramifiedLocus_iff.mp ?_⟩
  intro x hx
  by_contra hn
  exact (show f x ∈ Bᶜ from h hx) ⟨x,hn,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
