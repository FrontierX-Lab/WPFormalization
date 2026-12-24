import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGeometricPoints

/-! Finiteness for integral domains from their geometric point bounds in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [IsDomain B]

theorem FiniteLifts.of_normal [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CharZero A] (h : FiniteLifts A B) (hi : Function.Injective (algebraMap A B)) :
    ∀ (L : Type) [Field L] [Algebra B L] [IsFractionRing B L], Module.Finite A B := by
  intro L _ _ _
  let _ : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  have hAL : Function.Injective (algebraMap A L) := (IsFractionRing.injective B L).comp hi
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hAL
  let _ : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  have : IsScalarTower A (FractionRing A) L := FractionRing.isScalarTower_liftAlgebra A L
  have : Module.Finite (FractionRing A) L := h.finite_fraction _ _
  let C := integralClosure A L
  have : Module.Finite A C := IsIntegralClosure.finite A (FractionRing A) L C
  let f := (IsScalarTower.toAlgHom A B L).codRestrict C fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).algebraMap
  exact Module.Finite.of_injective f.toLinearMap
    (fun _ _ he => IsFractionRing.injective B L (congrArg Subtype.val he))

variable (K : Type) [Field K] [CharZero K] [Algebra K A] [Algebra.FiniteType K A]

include K in
theorem FiniteLifts.of_injective (h : FiniteLifts A B) (hi : Function.Injective (algebraMap A B)) :
    Module.Finite A B := by
  have : IsDomain A := hi.isDomain _
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let _ := f.toRingHom.toAlgebra
  let _ := ((algebraMap A B).comp f.toRingHom).toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite P A := hfin
  have : Algebra.IsIntegral P B := Algebra.IsIntegral.trans A
  have : Module.Finite P B := (h.restrict (A := P)).of_normal (hi.comp hf) (FractionRing B)
  exact Module.Finite.of_restrictScalars_finite P A B

include K in
theorem FiniteLifts.of_domain (h : FiniteLifts A B) : Module.Finite A B := by
  let v := algebraMap A B
  let P := A ⧸ RingHom.ker v
  let _ := v.kerLift.toAlgebra
  have : IsScalarTower A P B := IsScalarTower.of_algebraMap_eq fun a => (v.kerLift_mk a).symm
  have : Algebra.IsIntegral P B := Algebra.IsIntegral.tower_top A
  have hP : FiniteLifts P B := by
    intro L _ _ g
    apply (h L (g.comp (algebraMap A P))).subset
    intro f hf
    change f.comp (algebraMap P B) = g at hf
    change f.comp (algebraMap A B) = _
    rw [IsScalarTower.algebraMap_eq A P B, ← RingHom.comp_assoc, hf]
  have : Module.Finite P B := hP.of_injective K v.kerLift_injective
  exact Module.Finite.trans P B


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
