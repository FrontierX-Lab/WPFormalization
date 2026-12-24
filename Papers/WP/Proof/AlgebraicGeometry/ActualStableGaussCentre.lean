import Papers.WP.Proof.AlgebraicGeometry.ActualTargetLogarithmicValuation
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableSpecialComponentValuation

/-! The Gauss valuation with an actual normalized relative differential and
a prescribed nonvanishing coefficient on the source curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {g n : ℕ}
    (K : Type) [Field K] [Algebra V K]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection

/-- A valuation of the source curve at an actual point of the closed fibre. -/
structure ActualStableGaussCentre (x : X F) where
  B : Type
  [ring : CommRing B]
  [domain : IsDomain B]
  [valuation : ValuationRing B]
  [base : Algebra V B]
  [localBase : IsLocalHom (algebraMap V B)]
  L : Type
  [field : Field L]
  [ground : Algebra V L]
  [extension : Algebra K L]
  [embedding : Algebra B L]
  [groundTower : IsScalarTower V B L]
  [fieldTower : IsScalarTower V K L]
  [fraction : IsFractionRing B L]
  factor : ∀ z : L, ∃ (c : K) (a : B), IsUnit a ∧ algebraMap K L c * algebraMap B L a = z
  frame : Ω[B⁄V] ≃ₗ[B] B
  b : Spec (CommRingCat.of B) ⟶ X F
  centre : b (closedPoint B) = x
  projection : b ≫ p F = Spec.algebraMap V B
  [preimmersion : IsPreimmersion b]
  [flat : Flat b]

namespace ActualStableGaussCentre

attribute [instance] ring domain valuation base localBase field ground extension embedding
  groundTower fieldTower fraction preimmersion flat

variable {K F} {x : X F} (C : ActualStableGaussCentre K F x)

/-- The source coefficient is the actual Kähler differential in the chosen frame. -/
def derivative : Derivation V C.B C.B := C.frame.compDer (D V C.B)

omit [IsDomain V] [ValuationRing V] in
theorem derivative_nonzero : ∃ b, C.derivative b ≠ 0 := by
  by_contra! h
  have he (ω : Ω[C.B⁄V]) : C.frame ω = 0 := by
    have hm : ω ∈ Submodule.span C.B (Set.range (D V C.B)) := by
      rw [span_range_derivation]
      trivial
    induction hm using Submodule.span_induction with
    | mem b hb => obtain ⟨r,rfl⟩ := hb; exact h r
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | smul a b _ hb => rw [map_smul,hb,smul_zero]
  exact one_ne_zero ((C.frame.apply_symm_apply 1).symm.trans (he _))

omit [ValuationRing V] in
theorem dvd_derivative [IsFractionRing V K] (b : C.B) : b ∣ C.derivative b :=
  actualGaussDerivative_dvd K C.L C.factor C.derivative b

end ActualStableGaussCentre

variable [IsAlgClosed K] [IsFractionRing V K]

set_option maxHeartbeats 1900000 in
-- Extend the standard smooth frame to the local ring before equipping the generic ring with a field.
/-- Every special component supplies such a valuation, preserving any given nonzero
coordinate on the original affine chart. -/
theorem actualStableGaussCentre_exists
    (x : genericPoints ↥((p F).fiber (closedPoint V))) {U : (X F).Opens}
    (s : Γ(X F,U)) (hs : (p F).fiberι (closedPoint V) x.val ∈ (X F).basicOpen s) :
    ∃ C : ActualStableGaussCentre K F ((p F).fiberι (closedPoint V) x.val),
      ∃ hu : C.b ⁻¹ᵁ U = ⊤, IsUnit (affineTargetSectionMap C.b hu s) := by
  obtain ⟨A,hA,ha,j,P,hj,hq,hStd,rest⟩ :=
    actualPrestableSpecialComponent_valuation K F.prestable x s hs
  let B := Localization.AtPrime P.asIdeal
  let L := B ⊗[V] K
  let _ : Algebra K L := Algebra.TensorProduct.rightAlgebra
  obtain ⟨hc,hb,hl,hpre,hflat,hunit,hfield,hfrac,⟨hdom,hval⟩,hfac⟩ := rest
  let _ : Field L := hfield.toField
  let _ : Nontrivial A := P.nontrivial
  let _ : Algebra.IsStandardSmooth V A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_rank_eq_one (R := A) (M := Ω[A⁄V])).mpr
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1)
  let _ : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization P.asIdeal.primeCompl
  let f : Ω[B⁄V] ≃ₗ[B] B := (tensorKaehlerEquivOfFormallyEtale V A B).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl B B) e.symm ≪≫ₗ AlgebraTensorModule.rid A B B
  have h (z : L) : ∃ (c : K) (a : B), IsUnit a ∧ algebraMap K L c * algebraMap B L a = z := by
    obtain ⟨c,a,hu,he⟩ := hfac z
    refine ⟨c,a,hu,?_⟩
    change (1 : B) ⊗ₜ[V] c * (a ⊗ₜ[V] (1 : K)) = z
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact he
  refine ⟨{
    B := B
    L := L
    factor := h
    frame := f
    b := Spec.algebraMap A B ≫ j
    centre := hc
    projection := hb
    preimmersion := hpre
    flat := hflat },?_⟩
  exact hunit

end WP.AlgebraicGeometry.MarkedCurves
