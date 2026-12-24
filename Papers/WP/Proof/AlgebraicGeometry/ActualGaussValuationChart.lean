import Papers.WP.Proof.AlgebraicGeometry.ActualGaussValuationChartCore
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothValuationChart
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field

/-! The local ring at the generic point of an étale curve chart's special fibre.
The valuation on the base may have arbitrary rank. -/

noncomputable section
set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

section Relative

variable {D B L : Type} [CommRing D] [CommRing B] [CommRing L] [Algebra B L] [Algebra D L]

/-- The actual generic algebra is finite and reduced over the rational function
field. Relative integral closure and locality leave a single field factor. -/
theorem actualGaussChart_genericField [IsDomain D] [IsLocalRing B]
    [IsIntegrallyClosedIn B L] [Algebra.FormallyUnramified D L] [Algebra.EssFiniteType D L]
    (h : ∀ p : D, p ≠ 0 → IsUnit (algebraMap D L p)) :
    IsField L ∧ Algebra.IsAlgebraic D L := by
  let R := FractionRing D
  have hm (p : D⁰) : IsUnit (algebraMap D L p) :=
    h p (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
  let : Algebra R L := (IsLocalization.lift (S := R) hm).toAlgebra
  let : IsScalarTower D R L := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.lift_comp (S := R) hm).symm
  let : Algebra.FormallyUnramified R L := Algebra.FormallyUnramified.of_restrictScalars D R L
  let : Algebra.EssFiniteType R L := Algebra.EssFiniteType.of_comp D R L
  let : Module.Finite R L := Algebra.FormallyUnramified.finite_of_free R L
  let : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field R L
  let : IsArtinianRing L := isArtinian_of_tower R inferInstance
  let : Algebra.IsAlgebraic D R := IsLocalization.isAlgebraic R D⁰
  let : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.of_finite R L
  exact ⟨actualLocalReducedArtinianGeneric_isField B L, Algebra.IsAlgebraic.trans D R L⟩

end Relative

section Curve

variable (V K A B : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    [CommRing A] [Algebra V A] [Algebra.IsStandardSmoothOfRelativeDimension 1 V A]
    [CommRing B] [Algebra V B] [Algebra A B] [IsScalarTower V A B]

set_option maxHeartbeats 1000000 in
-- Both polynomial towers and the original tensor localization occur in the same field.
/-- At the generic point of each component of the actual special fibre there is a
valuation ring with unchanged value group. Every generic element is one base scalar
times a unit, so logarithmic derivatives only see the unit. -/
theorem actualStandardSmoothCurve_genericValuation (P : Ideal A) [P.IsPrime]
    (hP : ((maximalIdeal V).map (algebraMap V A)).IsMinimalPrime P)
    [IsLocalization.AtPrime B P] :
    IsField (B ⊗[V] K) ∧ IsFractionRing B (B ⊗[V] K) ∧
    (∃ h : IsDomain B, @ValuationRing B _ h) ∧
    ∀ x : B ⊗[V] K, ∃ (c : K) (a : B), IsUnit a ∧ a ⊗ₜ[V] c = x := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 V A
  let e := (MvPolynomial.uniqueAlgEquiv V (Fin 1)).symm
  let j := g.comp e.toAlgHom
  have he : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hj : j.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ he
    (show g.toRingHom.Etale from hg)
  let : Algebra V[X] A := j.toRingHom.toAlgebra
  let : Algebra.Etale V[X] A := hj
  let : IsScalarTower V V[X] A := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let : Algebra V[X] B := ((algebraMap A B).comp j.toRingHom).toAlgebra
  let : IsScalarTower V[X] A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower V V[X] B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply V A B, IsScalarTower.algebraMap_apply V V[X] A]
    rfl
  have hu (q : V[X]) (hq : ∃ i, q.coeff i = 1) : IsUnit (algebraMap V[X] B q) := by
    obtain ⟨i, hi⟩ := hq
    rw [IsScalarTower.algebraMap_apply V[X] A B, IsLocalization.AtPrime.isUnit_to_map_iff B P]
    change q ∉ P.under V[X]
    rw [actualFlatChart_specialGeneric_under V A P hP, Ideal.mem_map_C_iff]
    intro h
    exact notMem_maximalIdeal.mpr isUnit_one (hi ▸ h i)
  have hD := actualGaussChart_factorPolynomial K hu
  let L := B ⊗[V] K
  let : Algebra K L := Algebra.TensorProduct.rightAlgebra
  let : Algebra V[X] L := Algebra.TensorProduct.leftAlgebra (R := V) (A := B) (B := K)
  let : IsScalarTower V[X] B L := TensorProduct.isScalarTower_left
  let : Algebra.IsStandardSmooth V A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  let : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B P
  let : IsIntegrallyClosedIn B L :=
    actualSmoothValuationChart_integrallyClosed K P.primeCompl
  let : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization B P.primeCompl
  let : Algebra.FormallyUnramified A B :=
    Algebra.FormallyUnramified.of_isLocalization P.primeCompl
  let : Algebra.EssFiniteType V[X] B := Algebra.EssFiniteType.comp V[X] A B
  let : Algebra.FormallyUnramified V[X] B := Algebra.FormallyUnramified.comp V[X] A B
  let M := Algebra.algebraMapSubmonoid B V⁰
  let : IsLocalization M L := IsLocalization.tensor K V⁰
  let : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_isLocalization L M
  let : Algebra.FormallyUnramified B L := Algebra.FormallyUnramified.of_isLocalization M
  let : Algebra.EssFiniteType V[X] L := Algebra.EssFiniteType.comp V[X] B L
  let : Algebra.FormallyUnramified V[X] L := Algebra.FormallyUnramified.comp V[X] B L
  have hx (p : V[X]) (hp : p ≠ 0) : IsUnit (algebraMap V[X] L p) := by
    obtain ⟨c, a, hc, ha, h⟩ := hD p hp
    rw [IsScalarTower.algebraMap_apply V[X] B L, ← h, map_mul]
    exact (IsLocalization.map_units L
      (⟨algebraMap V B c, c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, rfl⟩ : M)).mul
        (ha.map (algebraMap B L))
  obtain ⟨hf, halg⟩ := actualGaussChart_genericField (B := B) hx
  let : Field L := hf.toField
  let hdom : IsDomain B := Function.Injective.isDomain (algebraMap B L)
    ((isIntegrallyClosedIn_iff (R := B) (A := L)).mp inferInstance).1
  obtain ⟨hfrac, hv, hfac⟩ := actualGaussChart_valuation_of_algebraic V V[X] B K L hD
  refine ⟨hf, hfrac, ⟨hdom, hv⟩, fun x => ?_⟩
  obtain ⟨c, a, ha, heq⟩ := hfac x
  refine ⟨c, a, ha, ?_⟩
  change (1 : B) ⊗ₜ[V] c * (a ⊗ₜ[V] (1 : K)) = x at heq
  rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at heq

end Curve

end WP.AlgebraicGeometry.MarkedCurves
