import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleOriginalCoordinateAtPrime
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleOpenFaithfullyFlatChart
import Mathlib.RingTheory.RingHom.StandardSmooth

/-! Original principal smooth neighbourhoods detected by actual étale lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

/-- A smooth one-dimensional lift on an actual affine étale chart gives a
standard-smooth principal neighbourhood of its original point. -/
theorem actualAffineSmoothDimensionOne_of_noetherian_etaleLift
    {K A B : Type} [CommRing K] [IsNoetherianRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FiniteType K A] [Algebra.Etale A B]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K B] (p : PrimeSpectrum B) :
    ∃ s : A, s ∉ p.asIdeal.comap (algebraMap A B) ∧
      ((algebraMap A (Localization.Away s)).comp (algebraMap K A)).IsStandardSmoothOfRelativeDimension 1 := by
  obtain ⟨a, d, hd, hCoordinate⟩ := actualEtale_originalPolynomialCoordinate_noetherian_atPrime (K := K) (A := A) p
  let C := Localization.Away d
  let : Algebra K C := inferInstance
  let : Algebra A C := inferInstance
  let : IsScalarTower A B C := inferInstance
  let : Algebra.Etale A C := RingHom.etale_algebraMap.mp (by
    rw [IsScalarTower.algebraMap_eq A B C]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr inferInstance)
      (RingHom.etale_algebraMap.mpr inferInstance))
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B C)) := by
    rw [PrimeSpectrum.localization_away_comap_range C d]
    exact hd
  obtain ⟨q, hq⟩ := hp
  obtain ⟨s, hs, hFF, hEt, hk⟩ := actualEtaleAffineChart_faithfullyFlatAt (A := A) q
  refine ⟨s, ?_, ?_⟩
  · rwa [show (p.asIdeal.comap (algebraMap A B)) = q.asIdeal.comap (algebraMap A C) by
      rw [← hq, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A B C]]
  let D := Localization.Away s
  let : Algebra A D := inferInstance
  let T := D ⊗[A] C
  let : Algebra K D := inferInstance
  let : IsScalarTower K A D := inferInstance
  let : Algebra.Etale D T := hEt
  let : Module.FaithfullyFlat D T := hFF
  let P := MvPolynomial (Fin 1) K
  let w : P →ₐ[K] C := MvPolynomial.aeval fun _ => algebraMap B C (algebraMap A B a)
  let v : P →ₐ[K] D := MvPolynomial.aeval fun _ => algebraMap A D a
  let j := (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := C)).toRingHom
  have hEq : (algebraMap D T).comp v.toRingHom = j.comp w.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change (algebraMap D T) (v (MvPolynomial.C x)) = j (w (MvPolynomial.C x))
      dsimp only [v, w]
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change (algebraMap A D (algebraMap K A x)) ⊗ₜ[A] (1 : C) =
        (1 : D) ⊗ₜ[A] algebraMap B C (algebraMap K B x)
      rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
      rw [IsScalarTower.algebraMap_apply A B C, ← IsScalarTower.algebraMap_apply K A B]
    · intro i
      change (algebraMap D T) (v (MvPolynomial.X i)) = j (w (MvPolynomial.X i))
      dsimp only [v, w]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      change (algebraMap A D a) ⊗ₜ[A] (1 : C) =
        (1 : D) ⊗ₜ[A] algebraMap B C (algebraMap A B a)
      simpa only [IsScalarTower.algebraMap_apply A B C] using
        (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := A) (A := D) (B := C) a)
  let : Algebra P D := v.toRingHom.toAlgebra
  let : Algebra P T := Algebra.TensorProduct.leftAlgebra
  let : IsScalarTower P D T := IsScalarTower.of_algebraMap_eq'
    (show algebraMap P T = (algebraMap D T).comp (algebraMap P D) from rfl)
  let : IsScalarTower K P D := IsScalarTower.of_algebraMap_eq fun x => (v.commutes x).symm
  let : Algebra.Etale P T := RingHom.etale_algebraMap.mp (by
    change ((algebraMap D T).comp v.toRingHom).Etale
    rw [hEq]
    exact RingHom.Etale.stableUnderComposition _ _ hCoordinate hk)
  let : Algebra.FiniteType K D := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A) inferInstance
  let : Algebra.FiniteType P D := Algebra.FiniteType.of_restrictScalars_finiteType K P D
  let : Algebra.FinitePresentation P D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Etale P D := actualEtale_of_faithfullyFlat_formallyEtale_postcomp (T := T)
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 P D :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 K D :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 1) (m := 0) K P D
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h

/-- A smooth original neighbourhood already follows from a lifted point
on an actual étale chart smooth of relative dimension one locally. -/
theorem actualAffineSmoothDimensionOne_of_locally_noetherian_etaleLift
    {K A B : Type} [CommRing K] [IsNoetherianRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FiniteType K A] [Algebra.Etale A B] (p : PrimeSpectrum B)
    (hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K B)) :
    ∃ s : A, s ∉ p.asIdeal.comap (algebraMap A B) ∧
      ((algebraMap A (Localization.Away s)).comp (algebraMap K A)).IsStandardSmoothOfRelativeDimension 1 := by
  obtain ⟨S, hS, H⟩ := hB
  have hp : ∃ d ∈ S, d ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (top_unique (hS ▸ Ideal.span_le.mpr h))
  obtain ⟨d, hd, hp⟩ := hp
  let D := Localization.Away d
  let : Algebra A D := inferInstance
  let : Algebra K D := inferInstance
  let : IsScalarTower K A D := inferInstance
  let : IsScalarTower A B D := inferInstance
  let : Algebra.Etale A D := RingHom.etale_algebraMap.mp (by
    rw [IsScalarTower.algebraMap_eq A B D]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr inferInstance)
      (RingHom.etale_algebraMap.mpr inferInstance))
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 K D :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp (by
      rw [IsScalarTower.algebraMap_eq K B D]
      exact H d hd)
  have hq : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B D)) := by
    rw [PrimeSpectrum.localization_away_comap_range D d]
    exact hp
  obtain ⟨q, hq⟩ := hq
  obtain ⟨a, ha, h⟩ := actualAffineSmoothDimensionOne_of_noetherian_etaleLift (K := K) (A := A) q
  refine ⟨a, ?_, h⟩
  rwa [← hq, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A B D]

theorem actualAffineSmoothDimensionOne_of_etaleLift
    {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FiniteType K A] [Algebra.Etale A B]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K B] (p : PrimeSpectrum B) :
    ∃ s : A, s ∉ p.asIdeal.comap (algebraMap A B) ∧
      ((algebraMap A (Localization.Away s)).comp (algebraMap K A)).IsStandardSmoothOfRelativeDimension 1 :=
  actualAffineSmoothDimensionOne_of_noetherian_etaleLift p


theorem actualAffineSmoothDimensionOne_of_locally_etaleLift
    {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FiniteType K A] [Algebra.Etale A B] (p : PrimeSpectrum B)
    (hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K B)) :
    ∃ s : A, s ∉ p.asIdeal.comap (algebraMap A B) ∧
      ((algebraMap A (Localization.Away s)).comp (algebraMap K A)).IsStandardSmoothOfRelativeDimension 1 :=
  actualAffineSmoothDimensionOne_of_locally_noetherian_etaleLift p hB


end WP.AlgebraicGeometry
