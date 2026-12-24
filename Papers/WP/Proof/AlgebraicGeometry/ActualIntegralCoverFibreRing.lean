import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverTensor

/-! Base change of a root-closed model to every field over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem localized (k : Type) [Field k] [Algebra R k] [IsFractionRing R k]
    [_root_.IsReduced A] : _root_.IsReduced (k ⊗[R] A) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (k ⊗[R] A) :=
    (Algebra.isLocalization_iff_isPushout R⁰ k).mpr inferInstance
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid A R⁰) _ inferInstance

theorem reduced_residue (p : Ideal R) [p.IsPrime]
    (h : (p.map (algebraMap R A)).IsRadical) :
    _root_.IsReduced (p.ResidueField ⊗[R] A) := by
  have : _root_.IsReduced (A ⧸ p.map (algebraMap R A)) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp h
  have : _root_.IsReduced (A ⊗[R] (R ⧸ p)) :=
    isReduced_of_injective _ (quotIdealMapEquivTensorQuot A p).symm.injective
  have : _root_.IsReduced ((R ⧸ p) ⊗[R] A) :=
    isReduced_of_injective _ (Algebra.TensorProduct.comm R (R ⧸ p) A).injective
  have : _root_.IsReduced (p.ResidueField ⊗[R ⧸ p] ((R ⧸ p) ⊗[R] A)) :=
    localized p.ResidueField
  exact isReduced_of_injective _
    (cancelBaseChange R (R ⧸ p) p.ResidueField p.ResidueField A).symm.injective

variable [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K]

include K in
theorem reduced_field (L : Type) [Field L] [Algebra R L]
    (h : ∀ p : Ideal R, p.IsPrime → (p.map (algebraMap R A)).IsRadical) :
    _root_.IsReduced (L ⊗[R] A) := by
  let p := RingHom.ker (algebraMap R L)
  have : p.IsPrime := RingHom.ker_isPrime _
  have : IsAlgClosed p.ResidueField := closed_residue K p
  have hu : p.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap R L) :=
    fun _ hx => isUnit_iff_ne_zero.mpr hx
  let : Algebra p.ResidueField L :=
    (Ideal.ResidueField.lift p (algebraMap R L) le_rfl hu).toAlgebra
  have : IsScalarTower R p.ResidueField L := IsScalarTower.of_algebraMap_eq fun x =>
    (Ideal.ResidueField.lift_algebraMap p (algebraMap R L) le_rfl hu x).symm
  have : _root_.IsReduced (p.ResidueField ⊗[R] A) := reduced_residue p (h p inferInstance)
  have : _root_.IsReduced (L ⊗[p.ResidueField] (p.ResidueField ⊗[R] A)) := reduced_tensor
  exact isReduced_of_injective _ (cancelBaseChange R p.ResidueField L L A).symm.injective


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
