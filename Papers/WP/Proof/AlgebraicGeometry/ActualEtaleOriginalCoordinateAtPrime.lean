import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleOriginalDifferentials
import Papers.WP.Proof.AlgebraicGeometry.ActualEtalePolynomialCoordinate
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! A smooth one-dimensional lifted point has an original algebraic coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

open Algebra KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry

/-- On an actual étale affine source smooth of relative dimension one, some
original curve coordinate makes a principal neighbourhood of the lifted point
étale over the literal affine line. -/
theorem actualEtale_originalPolynomialCoordinate_noetherian_atPrime
    {K A B : Type} [CommRing K] [IsNoetherianRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (p : PrimeSpectrum B) :
    ∃ (a : A) (d : B), d ∉ p.asIdeal ∧
      let C := Localization.Away d
      letI : Algebra K C := inferInstance
      (MvPolynomial.aeval (R := K) (σ := Fin 1)
        (fun _ => algebraMap B C (algebraMap A B a))).toRingHom.Etale := by
  let : Nontrivial B := p.nontrivial
  let : Algebra.IsStandardSmooth K B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_rank_eq_one (R := B) (M := Ω[B⁄K])).mpr
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1)
  obtain ⟨a, ha⟩ := actualEtale_originalDifferential_notMem (A := A) e.symm p
  let d := e.symm (D K B (algebraMap A B a))
  refine ⟨a, d, ha, ?_⟩
  let C := Localization.Away d
  let : Algebra K C := inferInstance
  let : IsScalarTower K B C := inferInstance
  let : Algebra.FormallyEtale B C := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)
  let : Algebra.FormallySmooth K C := Algebra.FormallySmooth.comp K B C
  let a' : C := algebraMap B C (algebraMap A B a)
  let ℓ : Ω[C⁄K] ≃ₗ[C] C :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B C).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl _ _) e.symm ≪≫ₗ
      AlgebraTensorModule.rid B C C
  have hℓ : ℓ (D K C a') = algebraMap B C d := by
    change (AlgebraTensorModule.rid B C C)
      ((AlgebraTensorModule.congr (LinearEquiv.refl _ _) e.symm)
        ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B C).symm (D K C a'))) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, AlgebraTensorModule.rid_tmul]
    change d • (1 : C) = _
    rw [Algebra.smul_def, mul_one]
  let u := (IsLocalization.Away.algebraMap_isUnit (S := C) d).unit
  let b := (Module.Basis.singleton (Fin 1) C).map ((LinearEquiv.smulOfUnit u).trans ℓ.symm)
  have hb (i : Fin 1) : b i = D K C a' := by
    apply ℓ.injective
    simp only [b, Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, hℓ]
    change (u : C) * 1 = _
    rw [mul_one]
    exact (IsLocalization.Away.algebraMap_isUnit (S := C) d).unit_spec
  let P := MvPolynomial (Fin 1) K
  let v : P →ₐ[K] C := MvPolynomial.aeval fun _ => a'
  let : Algebra P C := v.toRingHom.toAlgebra
  let : IsScalarTower K P C := IsScalarTower.of_algebraMap_eq fun x => (v.commutes x).symm
  let : Algebra.FiniteType K C := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K B) inferInstance
  let : Algebra.FiniteType P C := Algebra.FiniteType.of_restrictScalars_finiteType K P C
  let : Algebra.FinitePresentation P C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.etale_algebraMap.mpr (actualEtale_of_polynomial_coordinate_basis 1 (fun _ => a') b hb inferInstance)

theorem actualEtale_originalPolynomialCoordinate_atPrime
    {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (p : PrimeSpectrum B) :
    ∃ (a : A) (d : B), d ∉ p.asIdeal ∧
      let C := Localization.Away d
      letI : Algebra K C := inferInstance
      (MvPolynomial.aeval (R := K) (σ := Fin 1)
        (fun _ => algebraMap B C (algebraMap A B a))).toRingHom.Etale :=
  actualEtale_originalPolynomialCoordinate_noetherian_atPrime p


end WP.AlgebraicGeometry
