import Papers.WP.Proof.AlgebraicGeometry.ActualBranchSmoothProduct

/-! Smoothness of the actual normalization of a reduced finite cover of a principal line open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K : Type} [Field K] [CharZero K]
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Algebra C (FractionRing B)] [IsIntegralClosure C B (FractionRing B)]
    [IsScalarTower B C (FractionRing B)] [Module.Finite R B]
    [Module.IsTorsionFree R B] [_root_.IsReduced B]
    [Algebra K R] [Algebra K C] [IsScalarTower K R C]

include B in
theorem normalized_line_smooth [IsDedekindDomain R] [Algebra.FiniteType K R]
    (f : K[X] →ₐ[K] R) (hf : Function.Injective f) :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K C) := by
  let Q := FractionRing B
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  have : IsScalarTower R C Q := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R B Q, IsScalarTower.algebraMap_apply R B C,
      IsScalarTower.algebraMap_apply B C Q]
  obtain ⟨h, hi, ⟨e⟩⟩ := line_decomposition (R := R) (B := B) (C := C) (Q := Q)
  let D (p : MaximalSpectrum Q) := integralClosure R (Q ⧸ p.asIdeal)
  have : ∀ p, Module.Finite R (D p) := fun p => (h p).1
  have : ∀ p, IsDedekindDomain (D p) := fun p => (h p).2.1
  exact product_smooth (fun p => ↥(D p)) e (fun p => (h p).2.2) f hf

include B R in
theorem normalized_principal_smooth [Algebra K[X] R] [IsScalarTower K K[X] R]
    (d : K[X]) [IsLocalization.Away d R] (hd : d ≠ 0) :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K C) := by
  have : IsDomain R := IsLocalization.Away.isDomain R hd
  have h := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain K[X] h R
  have : Algebra.FinitePresentation K[X] R := .of_isLocalizationAway d
  have : Algebra.FiniteType K R := Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  exact normalized_line_smooth (B := B) (IsScalarTower.toAlgHom K K[X] R)
    (IsLocalization.injective R h)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
