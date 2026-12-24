import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableSpecialComponentChart
import Papers.WP.Proof.AlgebraicGeometry.ActualGaussValuationChart

/-! The valuation of an actual generically smooth component retains the
specified nonzero coefficient at its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct
open WP.Geometry.Prestable
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

section Component

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {g n : ℕ}
    (K : Type) [Field K] [IsAlgClosed K] [Algebra V K] [IsFractionRing V K]
    (X : PointedPrestableFamily (Spec (CommRingCat.of V)) g n)

set_option maxHeartbeats 1500000 in
-- Track the source through the standard open, its localization and the same closed point.
/-- The actual source test keeps a chosen unit coefficient at the original
special component, the local injection of the base, and the scalar-unit factorization. -/
theorem actualPrestableSpecialComponent_valuation
    (x : genericPoints ↥(X.projection.fiber (closedPoint V))) {U : X.curve.Opens}
    (s : Γ(X.curve, U)) (hs : X.projection.fiberι (closedPoint V) x.val ∈ X.curve.basicOpen s) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra V A)
      (j : Spec (CommRingCat.of A) ⟶ X.curve) (p : PrimeSpectrum A),
      IsOpenImmersion j ∧ j ≫ X.projection = Spec.algebraMap V A ∧
      Algebra.IsStandardSmoothOfRelativeDimension 1 V A ∧
      let B := Localization.AtPrime p.asIdeal
      let b := Spec.algebraMap A B ≫ j
      b (closedPoint B) = X.projection.fiberι (closedPoint V) x.val ∧
      b ≫ X.projection = Spec.algebraMap V B ∧ IsLocalHom (algebraMap V B) ∧
      IsPreimmersion b ∧ Flat b ∧
      (∃ h : b ⁻¹ᵁ U = ⊤, IsUnit (affineTargetSectionMap b h s)) ∧
      IsField (B ⊗[V] K) ∧ IsFractionRing B (B ⊗[V] K) ∧
      (∃ h : IsDomain B, @ValuationRing B _ h) ∧
      ∀ y : B ⊗[V] K, ∃ (c : K) (a : B), IsUnit a ∧ a ⊗ₜ[V] c = y := by
  obtain ⟨A, hA, a, j, p, hj, hq, hStd, hmin, rest⟩ :=
    actualPrestable_specialComponent_localCentre X x s hs
  refine ⟨A, hA, a, j, p, hj, hq, hStd, ?_⟩
  intro B b
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 V A := hStd
  let : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨hpoint, hbase, hl, hpre, hflat, hunit⟩ := rest
  exact ⟨hpoint, hbase, hl, hpre, hflat, hunit,
    actualStandardSmoothCurve_genericValuation V K A B p.asIdeal hmin⟩

end Component

end WP.AlgebraicGeometry.MarkedCurves
