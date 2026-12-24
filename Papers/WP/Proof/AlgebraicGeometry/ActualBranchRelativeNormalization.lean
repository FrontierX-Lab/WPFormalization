import Papers.WP.Proof.AlgebraicGeometry.ActualBranchHorizontalComponent

/-! Finiteness of relative normalization in a reduced finite flat generic algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

variable {V A B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [IsDomain A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [CommRing B] [Algebra A B]

variable {D : Type} [CommRing D] [IsDomain D] [Algebra A D] [Algebra D B]
    [IsScalarTower A D B] [Module.Finite D B] [Module.Flat D B] [IsNoetherianRing D]
    [_root_.IsReduced B]

set_option maxHeartbeats 1800000 in
-- Simultaneous scalar towers in the finitely many quotient fields of the original source.
theorem relative_finite (h : FiniteNormalization A) (M : Submonoid A)
    (hm : M ≤ A⁰) [IsLocalization M D]
    (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A B (algebraMap V A a))) :
    Module.Finite A (integralClosure A B) := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite D B
  let I := minimalPrimes B
  let : Finite I := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  let : ∀ P : I, P.val.IsPrime := fun P => P.property.1.1
  let L (P : I) := FractionRing (B ⧸ P.val)
  let : ∀ P : I, Field (L P) := fun P => inferInstanceAs (Field (FractionRing (B ⧸ P.val)))
  have hin (P : I) : Function.Injective (algebraMap D (B ⧸ P.val)) := by
    have ht := under_minimal (A := D) P.property
    have hb : P.val.under D ≤ ⊥ := ht.2 ⟨inferInstance, bot_le⟩ bot_le
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : algebraMap D B x ∈ P.val := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact hb hx'
  let : ∀ P : I, Module.Finite A (integralClosure A (L P)) := fun P =>
    horizontal_component h M hm (hin P) (L P)
  have hi (P : I) : Function.Injective (algebraMap A (L P)) := by
    rw [IsScalarTower.algebraMap_eq A (B ⧸ P.val) (L P),
      IsScalarTower.algebraMap_eq A D (B ⧸ P.val)]
    exact (IsFractionRing.injective _ _).comp
      ((hin P).comp (IsLocalization.injective D hm))
  let f (P : I) := (IsScalarTower.toAlgHom A (B ⧸ P.val) (L P)).comp
    (Ideal.Quotient.mkₐ A P.val)
  apply relative_components hv L hi (AlgHom.pi f)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hm' : x ∈ sInf (minimalPrimes B) := by
    apply Ideal.mem_sInf.mpr
    intro P hP
    have hz := congrFun hx (⟨P, hP⟩ : I)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.to_map_eq_zero_iff (K := L ⟨P, hP⟩)).mp hz)
  rw [show sInf (minimalPrimes B) = nilradical B from Ideal.sInf_minimalPrimes,
    nilradical_eq_zero] at hm'
  exact hm'

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
